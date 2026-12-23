import argparse
import asyncio
import contextlib
import json
import logging
import math
import os
import random
import signal
import sys
import threading
import time
from dataclasses import dataclass
from pathlib import Path
from queue import Queue, Empty
from typing import Any, Callable, Optional, Tuple

import tls_client

try:
    from PyQt6.QtWidgets import (
        QApplication, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout,
        QPushButton, QLabel, QLineEdit, QSpinBox, QTextEdit, QGroupBox,
        QCheckBox, QDoubleSpinBox, QFileDialog, QTabWidget, QSizePolicy
    )
    from PyQt6.QtCore import QThread, pyqtSignal, QTimer, Qt, QUrl
    from PyQt6.QtGui import (
        QFont, QPalette, QColor, QPainter, QImage, QDesktopServices
    )
    GUI_AVAILABLE = True
except ImportError:
    GUI_AVAILABLE = False

try:
    from PIL import Image, ImageDraw, ImageFilter, ImageChops
    PIL_AVAILABLE = True
    try:
        _NEAREST = Image.Resampling.NEAREST
    except AttributeError:
        _NEAREST = getattr(Image, "NEAREST", 0)
except ImportError:
    PIL_AVAILABLE = False
    _NEAREST = 0

try:
    from websockets.asyncio.client import connect
except ImportError:
    from websockets import connect

try:
    from websockets.proxy import Proxy
except Exception:
    Proxy = None

try:
    from websockets.exceptions import ConnectionClosed
except ImportError:
    class ConnectionClosed(Exception):
        rcvd = None

DEFAULT_CLIENT_TOKEN = "e1393935a959b4020a4491574f6490129f678acdaa92760471263db43487f823"
DISCORD_URL = "https://discord.gg/ftXDZU9e8q"

logger = logging.getLogger("kickbot")

GRADIENT = [
    (168, 85, 255),
    (200, 75, 235),
    (225, 65, 200),
    (245, 50, 155),
    (255, 40, 110),
    (255, 30, 85),
    (255, 26, 78),
]

BG_ASCII = (30, 30, 30)

LOGO_ASCII = r"""

                                           @@@@@
                                        @@@@
                                     @@@@            @
                                    @@@              @
                                  @@@               *@@
                                 @@@                @@@                  @@@
                                @@*                 @@@                   @@@
                               @@@                  @@@                    @@@
                              @@@                  @@@@@                    @@@
                              @@                   @@@@@                     @@@
                             @@@                   @@ @@                      @@
                             @@                  @@@  @@        @@            @@
                            @@@                @@@    @@@@@@@@@@@@@@@@        @@@
                            @@@              @@@      @@@@@@@@@@@@  @@@@@     @@@
                            @@@              @@@                     @@@@@@   @@@
                             @@               @@@     @@@@@@@@@@@@@@@@@       @@.
                             @@@                @@@   @@        @@@           @@
                             @@@                  @@  @@                     @@@
                              @@@                  @@@@@                    @@@
                               @@                  @@@@@                    @@
                                @@                 @@@@                    @@
                                :@@                @@@@                   @@@
                                  @@@               @@@                 @@@
                                   @@@@             @@@               @@@@
                                     @@@@           @@              @@@@
                                       @@@@@        @@           @@@@@
                                          @@@@@@*    @       @@@@@@
                                              @@@@@@ @ @@@@@@@@
"""


def grad_rgb(t: float):
    t = max(0.0, min(1.0, t))
    n = len(GRADIENT) - 1
    pos = t * n
    lo = int(pos)
    hi = min(lo + 1, n)
    f = pos - lo
    a, b = GRADIENT[lo], GRADIENT[hi]
    return (
        int(a[0] + (b[0] - a[0]) * f),
        int(a[1] + (b[1] - a[1]) * f),
        int(a[2] + (b[2] - a[2]) * f),
    )


def load_config_file(path: str) -> dict[str, Any]:
    config_path = Path(path)
    if not config_path.exists():
        raise SystemExit(f"Config file not found: {path}")
    with config_path.open("r", encoding="utf-8") as handle:
        data = json.load(handle)
    if not isinstance(data, dict):
        raise SystemExit("Config file root object must be a JSON object.")
    return data


def generate_user_agent() -> str:
    bases = [
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64)",
        "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7)",
        "Mozilla/5.0 (X11; Linux x86_64)",
        "Mozilla/5.0 (iPhone; CPU iPhone OS 17_6 like Mac OS X)",
    ]
    chrome = f"{random.randint(123, 129)}.0.{random.randint(6000, 8200)}.{random.randint(10, 999)}"
    return f"{random.choice(bases)} AppleWebKit/537.36 (KHTML, like Gecko) Chrome/{chrome} Safari/537.36"


@dataclass(slots=True)
class Settings:
    channel: str
    viewer_goal: int
    max_concurrent: Optional[int]
    proxy_file: str
    client_token: str
    proxy_permits: int = 10
    keepalive_range: Tuple[float, float] = (13.0, 21.0)
    ping_period: int = 6
    retry_delay_range: Tuple[float, float] = (2.0, 6.0)
    ramp_delay_range: Tuple[float, float] = (2.0, 4.5)
    auto_start: bool = False
    status_interval: float = 45.0
    proxy_cooldown: float = 45.0
    log_file: Optional[str] = None
    verbose: bool = False
    http_gate: Optional[int] = None
    http_rps: Optional[float] = 50.0
    log_queue: Optional["Queue[str]"] = None
    stats_callback: Optional[Callable[["StatsSnapshot"], None]] = None
    config_source: Optional[str] = None

    def effective_concurrency(self, proxy_count: int) -> int:
        per_proxy_cap = proxy_count * self.proxy_permits if proxy_count else self.viewer_goal
        requested = self.max_concurrent or self.viewer_goal
        return max(1, min(requested, per_proxy_cap, self.viewer_goal))


@dataclass(slots=True)
class ProxyEntry:
    raw: str
    http_url: str
    ws_proxy: Optional["Proxy"]

    @property
    def label(self) -> str:
        if "@" in self.raw:
            return self.raw.split("@", 1)[1]
        return self.raw


class ProxyPool:
    def __init__(self, entries, invalid=0, cooldown=45.0, permits=10):
        self._entries = entries
        self._invalid = invalid
        self.cooldown = max(0.0, cooldown)
        self.permits = max(1, int(permits))
        self._cooldowns: dict[str, float] = {}
        self._in_use: dict[str, int] = {}

    @property
    def count(self) -> int:
        return len(self._entries)

    @property
    def invalid(self) -> int:
        return self._invalid

    def sample(self) -> Optional[ProxyEntry]:
        if not self._entries:
            return None
        now = time.monotonic()
        ready = [e for e in self._entries if self._cooldowns.get(e.raw, 0.0) <= now]
        if ready:
            free = [e for e in ready if self._in_use.get(e.raw, 0) < self.permits]
            return random.choice(free or ready)
        return min(self._entries, key=lambda e: self._cooldowns.get(e.raw, now + self.cooldown))

    def try_acquire(self, proxy: Optional[ProxyEntry]) -> bool:
        if proxy is None:
            return True
        cur = self._in_use.get(proxy.raw, 0)
        if cur >= self.permits:
            return False
        self._in_use[proxy.raw] = cur + 1
        return True

    def release(self, proxy: Optional[ProxyEntry]) -> None:
        if proxy is None:
            return
        cur = self._in_use.get(proxy.raw, 0)
        if cur <= 1:
            self._in_use.pop(proxy.raw, None)
        else:
            self._in_use[proxy.raw] = cur - 1

    def mark_failure(self, proxy: Optional[ProxyEntry]) -> None:
        if proxy:
            self._cooldowns[proxy.raw] = time.monotonic() + self.cooldown

    def mark_success(self, proxy: Optional[ProxyEntry]) -> None:
        if proxy:
            self._cooldowns.pop(proxy.raw, None)

    @classmethod
    def from_file(cls, path: str, cooldown: float, permits: int = 10) -> "ProxyPool":
        if not os.path.exists(path):
            logger.warning("Proxy file not found (%s). Starting in proxyless mode.", path)
            return cls([], 0, cooldown, permits)
        with open(path, "r", encoding="utf-8") as file:
            raw_lines = [line.strip() for line in file if line.strip()]
        valid_entries: list[ProxyEntry] = []
        invalid = 0
        for line in raw_lines:
            entry = build_proxy_entry(line)
            if entry:
                valid_entries.append(entry)
            else:
                invalid += 1
        if valid_entries:
            logger.info("%d proxies loaded.", len(valid_entries))
        else:
            logger.warning("No valid proxies, continuing proxyless.")
        if invalid:
            logger.warning("%d lines skipped due to format errors.", invalid)
        if Proxy is None and valid_entries:
            logger.warning("Websocket proxy support unavailable. WS traffic will go proxyless.")
        return cls(valid_entries, invalid, cooldown, permits)


def build_proxy_entry(line: str) -> Optional[ProxyEntry]:
    raw = line.strip()
    if not raw:
        return None
    rest = raw
    if "://" in rest:
        scheme, rest = rest.split("://", 1)
        if scheme.lower() not in ("http", "https"):
            return None
    username = None
    password = None
    if "@" in rest:
        auth_part, host_part = rest.rsplit("@", 1)
        if ":" not in auth_part or ":" not in host_part:
            return None
        username, password = auth_part.split(":", 1)
        host, port = host_part.rsplit(":", 1)
    elif rest.count(":") == 3:
        host, port, username, password = rest.split(":", 3)
    elif rest.count(":") == 1:
        host, port = rest.split(":", 1)
    else:
        return None
    if not host or not port.isdigit():
        return None
    if username is not None and password is not None:
        http_url = f"http://{username}:{password}@{host}:{port}"
    else:
        http_url = f"http://{host}:{port}"
    return ProxyEntry(raw=raw, http_url=http_url, ws_proxy=http_url)


class KickHttpClient:
    def __init__(self, client_token: str, proxy: Optional[ProxyEntry]):
        self.session = tls_client.Session(
            client_identifier="chrome_124", random_tls_extension_order=True
        )
        self.session.timeout = 25
        self.request_timeout = 25
        self.client_token = client_token
        self.session.headers.update({
            "User-Agent": generate_user_agent(),
            "Accept": "application/json, text/plain, */*",
            "Origin": "https://kick.com",
            "Referer": "https://kick.com/",
            "Accept-Language": "en-US,en;q=0.9",
        })
        if proxy:
            self.session.proxies = {"http": proxy.http_url, "https": proxy.http_url}

    def _get(self, url: str) -> Any:
        try:
            return self.session.get(url, timeout_seconds=self.request_timeout)
        except Exception as exc:
            raise RuntimeError(f"{url} request failed: {exc}") from exc

    async def fetch_token(self) -> str:
        def _get_token() -> str:
            self._get("https://kick.com")
            self.session.headers.update({"X-CLIENT-TOKEN": self.client_token})
            response = self._get("https://websockets.kick.com/viewer/v1/token")
            if response.status_code >= 400:
                raise RuntimeError(f"Token request returned {response.status_code}: {response.text[:120]}")
            data = response.json()
            return data["data"]["token"]
        return await asyncio.to_thread(_get_token)

    async def fetch_channel_id(self, channel: str) -> int:
        def _get_channel() -> int:
            response = self._get(f"https://kick.com/api/v2/channels/{channel}")
            if response.status_code >= 400:
                raise RuntimeError(f"Channel request returned {response.status_code}: {response.text[:120]}")
            data = response.json()
            channel_id = data.get("id") or data.get("data", {}).get("id")
            if channel_id is None:
                raise ValueError("No channel id field in API response.")
            return int(channel_id)
        return await asyncio.to_thread(_get_channel)

    def close(self) -> None:
        try:
            self.session.close()
        except Exception:
            pass


@dataclass(slots=True)
class StatsSnapshot:
    active: int
    total: int
    failures: int
    retries: int


class StatsTracker:
    def __init__(self) -> None:
        self._lock = asyncio.Lock()
        self._active = 0
        self._total = 0
        self._failures = 0
        self._retries = 0
        self._rate_limit_429 = 0
        self._last_429_time = 0.0

    async def connection_started(self) -> None:
        async with self._lock:
            self._active += 1
            self._total += 1

    async def connection_closed(self) -> None:
        async with self._lock:
            self._active = max(0, self._active - 1)

    async def record_failure(self) -> None:
        async with self._lock:
            self._failures += 1

    async def record_retry(self) -> None:
        async with self._lock:
            self._retries += 1

    async def record_429(self) -> None:
        async with self._lock:
            self._rate_limit_429 += 1
            self._last_429_time = time.monotonic()

    async def get_429_backoff(self) -> float:
        async with self._lock:
            if self._rate_limit_429 == 0:
                return 0.0
            elapsed = time.monotonic() - self._last_429_time
            if elapsed > 60:
                self._rate_limit_429 = 0
                return 0.0
            return min(5 * (2 ** (self._rate_limit_429 - 1)), 60)

    async def snapshot(self) -> StatsSnapshot:
        async with self._lock:
            return StatsSnapshot(
                active=self._active, total=self._total,
                failures=self._failures, retries=self._retries,
            )


class AsyncRateLimiter:
    def __init__(self, rate: Optional[float]) -> None:
        cleaned = None
        if rate is not None:
            cleaned = float(rate)
            if cleaned <= 0:
                cleaned = None
        self.rate = cleaned
        self._lock = asyncio.Lock()
        self._next_time = 0.0

    async def wait(self) -> None:
        if self.rate is None:
            return
        interval = 1.0 / self.rate
        async with self._lock:
            now = time.monotonic()
            if self._next_time <= now:
                self._next_time = now + interval
                return
            wait_time = self._next_time - now
            self._next_time += interval
        await asyncio.sleep(wait_time)


class GuiQueueHandler(logging.Handler):
    def __init__(self, queue: "Queue[str]") -> None:
        super().__init__()
        self.queue = queue

    def emit(self, record: logging.LogRecord) -> None:
        try:
            msg = self.format(record)
        except Exception:
            return
        try:
            self.queue.put_nowait(msg)
        except Exception:
            pass


def configure_logging(settings: Settings) -> None:
    level = logging.DEBUG if settings.verbose else logging.INFO
    handlers: list[logging.Handler] = [logging.StreamHandler()]
    if settings.log_file:
        handlers.append(logging.FileHandler(settings.log_file, encoding="utf-8"))
    if settings.log_queue is not None:
        qh = GuiQueueHandler(settings.log_queue)
        qh.setFormatter(logging.Formatter("%(asctime)s | %(levelname)-7s | %(message)s"))
        handlers.append(qh)
    logging.basicConfig(
        level=level,
        format="%(asctime)s | %(levelname)-7s | %(message)s",
        handlers=handlers,
        force=True,
    )


def format_worker_label(worker_id: int, proxy: Optional[ProxyEntry]) -> str:
    origin = proxy.label if proxy else "proxyless"
    return f"[{worker_id:04d} | {origin[:30]}]"


def retry_delay(settings: Settings) -> float:
    low, high = settings.retry_delay_range
    if low > high:
        low, high = high, low
    return random.uniform(low, high)


def ramp_delay(settings: Settings) -> float:
    low, high = settings.ramp_delay_range
    if low > high:
        low, high = high, low
    return random.uniform(low, high)


def publish_stats(settings: Settings, snapshot: StatsSnapshot) -> None:
    cb = settings.stats_callback
    if cb is None:
        return
    try:
        cb(snapshot)
    except Exception:
        pass


async def status_reporter(stats: StatsTracker, settings: Settings, stop_event: asyncio.Event) -> None:
    interval = max(5.0, settings.status_interval)
    while True:
        try:
            await asyncio.wait_for(stop_event.wait(), timeout=interval)
        except asyncio.TimeoutError:
            snapshot = await stats.snapshot()
            publish_stats(settings, snapshot)
            logger.info(
                "Status | active=%d total=%d failures=%d retries=%d",
                snapshot.active, snapshot.total, snapshot.failures, snapshot.retries,
            )
            continue
        break
    snapshot = await stats.snapshot()
    publish_stats(settings, snapshot)
    logger.info(
        "Final | active=%d total=%d failures=%d retries=%d",
        snapshot.active, snapshot.total, snapshot.failures, snapshot.retries,
    )


async def maintain_view_connection(
    token: str, channel_id: int, worker_id: int, settings: Settings,
    proxy: Optional[ProxyEntry], stop_event: asyncio.Event,
) -> None:
    headers = {
        "User-Agent": generate_user_agent(),
        "Origin": "https://kick.com",
        "Cookie": f"client_token={settings.client_token}",
        "Pragma": "no-cache",
        "Cache-Control": "no-cache",
    }
    url = f"wss://websockets.kick.com/viewer/v1/connect?token={token}"
    connect_kwargs = {
        "additional_headers": headers,
        "ping_interval": None,
        "open_timeout": 25,
        "close_timeout": 20,
    }
    if proxy and proxy.ws_proxy:
        connect_kwargs["proxy"] = proxy.ws_proxy
    handshake_payload = json.dumps(
        {"type": "channel_handshake", "data": {"message": {"channelId": channel_id}}}
    )
    ping_payload = json.dumps({"type": "ping"})

    async with connect(url, **connect_kwargs) as ws:
        label = format_worker_label(worker_id, proxy)
        await ws.send(handshake_payload)
        logger.info("%s websocket opened.", label)

        async def _drain_incoming() -> None:
            try:
                async for message in ws:
                    if settings.verbose and isinstance(message, str):
                        logger.debug("%s recv: %s", label, message[:200])
            except ConnectionClosed as exc:
                logger.debug("%s server closed (code=%s).", label, getattr(exc, "rcvd", None))
            except asyncio.CancelledError:
                raise
            except Exception as exc:
                logger.debug("%s receiver stopped: %s", label, exc)

        reader = asyncio.create_task(_drain_incoming(), name=f"reader-{worker_id}")
        try:
            iteration = 0
            low, high = settings.keepalive_range
            low, high = (low, high) if low <= high else (high, low)
            while True:
                delay = random.uniform(low, high)
                try:
                    await asyncio.wait_for(stop_event.wait(), timeout=delay)
                    logger.info("%s stop signal received.", label)
                    break
                except asyncio.TimeoutError:
                    pass
                iteration += 1
                payload = ping_payload if iteration % settings.ping_period == 0 else handshake_payload
                await ws.send(payload)
        finally:
            reader.cancel()
            with contextlib.suppress(asyncio.CancelledError, Exception):
                await reader
        await ws.close()
        logger.info("%s websocket closed.", label)


async def viewer_worker(
    worker_id: int, settings: Settings, proxy_pool: ProxyPool, channel_id: int,
    http_gate: asyncio.Semaphore, http_rate_limiter: AsyncRateLimiter,
    stop_event: asyncio.Event, stats: StatsTracker,
) -> None:
    consecutive_429 = 0
    client: Optional[KickHttpClient] = None
    client_proxy: Optional[str] = None
    try:
        while not stop_event.is_set():
            proxy = proxy_pool.sample()
            label = format_worker_label(worker_id, proxy)
            if not proxy_pool.try_acquire(proxy):
                await asyncio.sleep(1.0)
                continue
            try:
                token: Optional[str] = None
                need_retry = False
                is_429 = False
                if client is None or client_proxy != (proxy.raw if proxy else None):
                    if client is not None:
                        client.close()
                    client = KickHttpClient(settings.client_token, proxy)
                    client_proxy = proxy.raw if proxy else None
                global_backoff = await stats.get_429_backoff()
                if global_backoff > 0:
                    logger.warning("%s Global 429 backoff: waiting %.1f seconds...", label, global_backoff)
                    await asyncio.sleep(global_backoff)
                await asyncio.sleep(ramp_delay(settings))
                if stop_event.is_set():
                    break
                await http_rate_limiter.wait()
                async with http_gate:
                    try:
                        token = await client.fetch_token()
                        consecutive_429 = 0
                    except Exception as exc:
                        need_retry = True
                        error_msg = str(exc)
                        if "429" in error_msg:
                            is_429 = True
                            consecutive_429 += 1
                            await stats.record_429()
                            logger.warning("%s HTTP Rate limit! (429 #%d)", label, consecutive_429)
                        elif "403" in error_msg or "503" in error_msg:
                            consecutive_429 = 0
                            logger.warning("%s Token fetch blocked (%s)", label, error_msg[:100])
                        else:
                            consecutive_429 = 0
                            logger.warning("%s Token fetch failed: %s", label, exc)
                        await stats.record_retry()
                        proxy_pool.mark_failure(proxy)
                if need_retry or token is None:
                    if stop_event.is_set():
                        break
                    if is_429:
                        await asyncio.sleep(min(consecutive_429 * 3, 30))
                    else:
                        await asyncio.sleep(retry_delay(settings))
                    continue
                await stats.connection_started()
                delay_after_error = None
                try:
                    await maintain_view_connection(token, channel_id, worker_id, settings, proxy, stop_event)
                    proxy_pool.mark_success(proxy)
                    consecutive_429 = 0
                except asyncio.CancelledError:
                    raise
                except Exception as exc:
                    error_msg = str(exc)
                    if "429" in error_msg:
                        is_429 = True
                        consecutive_429 += 1
                        await stats.record_429()
                        logger.warning("%s WS Rate limit! (429 #%d)", label, consecutive_429)
                    else:
                        consecutive_429 = 0
                        logger.warning("%s Connection dropped: %s", label, exc)
                    await stats.record_failure()
                    proxy_pool.mark_failure(proxy)
                    if is_429:
                        delay_after_error = min(consecutive_429 * 5, 60)
                    else:
                        delay_after_error = retry_delay(settings)
                finally:
                    await stats.connection_closed()
                if stop_event.is_set():
                    break
                if delay_after_error:
                    await asyncio.sleep(delay_after_error)
            finally:
                proxy_pool.release(proxy)
    finally:
        if client is not None:
            client.close()


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Kick.com viewer bot")
    parser.add_argument("--config")
    parser.add_argument("-c", "--channel")
    parser.add_argument("-n", "--viewers", type=int)
    parser.add_argument("-m", "--max-concurrency", type=int)
    parser.add_argument("-p", "--proxy-file")
    parser.add_argument("--client-token")
    parser.add_argument("--proxy-permits", type=int)
    parser.add_argument("--retry-delay", type=float, nargs=2, metavar=("MIN", "MAX"))
    parser.add_argument("--ramp-delay", type=float, nargs=2, metavar=("MIN", "MAX"))
    parser.add_argument("--keepalive", type=float, nargs=2, metavar=("MIN", "MAX"))
    parser.add_argument("--ping-period", type=int)
    parser.add_argument("--auto-start", action=argparse.BooleanOptionalAction, default=None)
    parser.add_argument("--proxy-cooldown", type=float)
    parser.add_argument("--status-interval", type=float)
    parser.add_argument("--http-gate", type=int)
    parser.add_argument("--http-rps", type=float)
    parser.add_argument("--log-file")
    parser.add_argument("--verbose", action=argparse.BooleanOptionalAction, default=None)
    return parser.parse_args()


def pick_value(cli_value, config_value, default):
    if cli_value is not None:
        return cli_value
    if config_value is not None:
        return config_value
    return default


def pick_range(cli_value, config_value, default):
    value = cli_value if cli_value is not None else config_value
    if value is None:
        return default
    if len(value) != 2:
        raise SystemExit("Ranges must contain two values (min max).")
    low, high = float(value[0]), float(value[1])
    if low > high:
        low, high = high, low
    return (low, high)


def pick_bool(cli_value, config_value, default):
    if cli_value is not None:
        return cli_value
    if config_value is not None:
        return bool(config_value)
    return default


def build_settings(args, *, log_queue=None) -> Settings:
    config: dict[str, Any] = {}
    if args.config:
        config = load_config_file(args.config)
    channel_source = pick_value(args.channel, config.get("channel"), None)
    if not channel_source:
        channel_source = input("Channel name: ").strip()
    channel = channel_source.lower()
    if not channel:
        raise SystemExit("Channel name cannot be empty.")
    if args.viewers is None and "viewers" not in config:
        while True:
            raw = input("How many viewers to send? (e.g., 1000): ").strip()
            try:
                viewers_value = int(raw)
                if viewers_value <= 0:
                    raise ValueError
                break
            except ValueError:
                print("Please enter an integer of 1 or greater (e.g., 1000).")
        requested_viewers = viewers_value
    else:
        requested_viewers = pick_value(args.viewers, config.get("viewers"), 10_000)
    viewer_goal = max(1, min(10_000, int(requested_viewers)))
    max_concurrency = pick_value(args.max_concurrency, config.get("max_concurrency"), None)
    if max_concurrency is not None:
        max_concurrency = max(1, int(max_concurrency))
    proxy_file = pick_value(args.proxy_file, config.get("proxy_file"), "proxy.txt")
    client_token = pick_value(args.client_token, config.get("client_token"), DEFAULT_CLIENT_TOKEN)
    proxy_permits = max(1, int(pick_value(args.proxy_permits, config.get("proxy_permits"), 10)))
    retry_range = pick_range(args.retry_delay, config.get("retry_delay"), (2.0, 6.0))
    ramp_delay_range = pick_range(args.ramp_delay, config.get("ramp_delay"), (2.0, 4.5))
    keepalive_range = pick_range(args.keepalive, config.get("keepalive"), (13.0, 21.0))
    ping_period = max(1, int(pick_value(args.ping_period, config.get("ping_period"), 6)))
    auto_start = pick_bool(args.auto_start, config.get("auto_start"), False)
    status_interval = max(5.0, float(pick_value(args.status_interval, config.get("status_interval"), 45.0)))
    proxy_cooldown = max(0.0, float(pick_value(args.proxy_cooldown, config.get("proxy_cooldown"), 45.0)))
    base_gate = (viewer_goal // 150) or 1
    default_http_gate = min(viewer_goal, max(80, base_gate))
    raw_http_gate = pick_value(args.http_gate, config.get("http_gate"), default_http_gate)
    if raw_http_gate is None:
        http_gate = None
    else:
        raw_gate_value = int(raw_http_gate)
        http_gate = None if raw_gate_value <= 0 else max(1, raw_gate_value)
    default_http_rps = min(90.0, max(25.0, viewer_goal / 800.0))
    http_rps_value = pick_value(args.http_rps, config.get("http_rps"), default_http_rps)
    if http_rps_value is None:
        http_rps = None
    else:
        http_rps = float(http_rps_value)
        if http_rps <= 0:
            http_rps = None
    log_file = pick_value(args.log_file, config.get("log_file"), None)
    verbose = pick_bool(args.verbose, config.get("verbose"), False)
    return Settings(
        channel=channel, viewer_goal=viewer_goal, max_concurrent=max_concurrency,
        proxy_file=proxy_file, client_token=client_token, proxy_permits=proxy_permits,
        keepalive_range=keepalive_range, ping_period=ping_period,
        retry_delay_range=retry_range, ramp_delay_range=ramp_delay_range,
        auto_start=auto_start, status_interval=status_interval,
        proxy_cooldown=proxy_cooldown, log_file=log_file, verbose=verbose,
        http_gate=http_gate, http_rps=http_rps, log_queue=log_queue,
        config_source=args.config,
    )


async def resolve_channel_id(settings: Settings, proxy_pool: ProxyPool) -> int:
    last_error: Optional[Exception] = None
    for attempt in range(1, 6):
        proxy = proxy_pool.sample()
        client = KickHttpClient(settings.client_token, proxy)
        try:
            channel_id = await client.fetch_channel_id(settings.channel)
            proxy_pool.mark_success(proxy)
            return channel_id
        except Exception as exc:
            last_error = exc
            proxy_pool.mark_failure(proxy)
            logger.warning("Channel lookup attempt %d/5 failed: %s", attempt, exc)
            await asyncio.sleep(retry_delay(settings))
        finally:
            client.close()
    raise SystemExit(f"Could not resolve channel '{settings.channel}': {last_error}")


async def run_bot(settings: Settings, external_stop_event: Optional[asyncio.Event] = None) -> None:
    proxy_pool = ProxyPool.from_file(settings.proxy_file, settings.proxy_cooldown, settings.proxy_permits)
    slot_count = settings.effective_concurrency(proxy_pool.count)

    logger.info("Resolving channel '%s'...", settings.channel)
    channel_id = await resolve_channel_id(settings, proxy_pool)
    logger.info("Channel '%s' resolved (id %d).", settings.channel, channel_id)

    logger.info("Channel: %s", settings.channel)
    logger.info("Target viewer request: %d", settings.viewer_goal)
    logger.info("Available proxies: %d (invalid: %d)", proxy_pool.count, proxy_pool.invalid)
    logger.info("Active connections to be made: %d", slot_count)
    logger.info(
        "Retry interval: %.1f-%.1fs | Keepalive: %.1f-%.1fs",
        settings.retry_delay_range[0], settings.retry_delay_range[1],
        settings.keepalive_range[0], settings.keepalive_range[1],
    )
    gate_info = "unlimited" if settings.http_gate is None else str(settings.http_gate)
    rate_info = "unlimited" if settings.http_rps is None else f"{settings.http_rps:.0f}/s"
    logger.info(
        "HTTP gate: %s | Ramp jitter: %.2f-%.2fs | HTTP RPS: %s",
        gate_info, settings.ramp_delay_range[0], settings.ramp_delay_range[1], rate_info,
    )

    if not settings.auto_start:
        if settings.log_queue is None:
            input("Press ENTER to start...")
    if slot_count <= 0:
        raise SystemExit("No workers to run.")

    stop_event = external_stop_event or asyncio.Event()
    loop = asyncio.get_running_loop()
    allow_signal_handlers = (
        external_stop_event is None and threading.current_thread() is threading.main_thread()
    )
    if allow_signal_handlers:
        for sig in (signal.SIGINT, signal.SIGTERM):
            try:
                loop.add_signal_handler(sig, stop_event.set)
            except NotImplementedError:
                signal.signal(sig, lambda *_: stop_event.set())

    default_exception_handler = loop.default_exception_handler

    def _loop_exception_handler(l, context):
        if isinstance(context.get("exception"), asyncio.InvalidStateError):
            return
        default_exception_handler(context)

    loop.set_exception_handler(_loop_exception_handler)

    if settings.http_gate is None:
        http_gate_size = slot_count
    else:
        http_gate_size = max(1, min(settings.http_gate, slot_count))
    http_gate = asyncio.Semaphore(http_gate_size)
    http_rate_limiter = AsyncRateLimiter(settings.http_rps)
    stats = StatsTracker()
    status_task = asyncio.create_task(
        status_reporter(stats, settings, stop_event), name="status-reporter"
    )

    workers = [
        asyncio.create_task(
            viewer_worker(
                i + 1, settings, proxy_pool, channel_id, http_gate, http_rate_limiter, stop_event, stats
            ),
            name=f"viewer-{i+1}",
        )
        for i in range(slot_count)
    ]

    logger.info("%d workers ready. Press CTRL+C to exit.", len(workers))

    try:
        await stop_event.wait()
    finally:
        stop_event.set()
        for task in workers:
            task.cancel()
        await asyncio.gather(*workers, return_exceptions=True)
        status_task.cancel()
        with contextlib.suppress(asyncio.CancelledError):
            await status_task
        logger.info("Bot stopped.")


if GUI_AVAILABLE:
    class BotThread(QThread):
        log_signal = pyqtSignal(str)
        stats_signal = pyqtSignal(object)
        finished_signal = pyqtSignal()

        def __init__(self, settings):
            super().__init__()
            self.settings = settings
            self.stop_event = None
            self.loop = None

        def run(self):
            self.loop = asyncio.new_event_loop()
            asyncio.set_event_loop(self.loop)
            self.stop_event = asyncio.Event()
            self.settings.stats_callback = lambda snapshot: self.stats_signal.emit(snapshot)
            try:
                self.loop.run_until_complete(run_bot(self.settings, self.stop_event))
            except (Exception, SystemExit) as e:
                self.log_signal.emit(f"ERROR: {e}")
            finally:
                self.loop.close()
                self.finished_signal.emit()

        def stop(self):
            if self.stop_event and self.loop:
                self.loop.call_soon_threadsafe(self.stop_event.set)

    class ASCIILogoWidget(QWidget):
        def __init__(self, parent=None):
            super().__init__(parent)
            self.setMinimumHeight(220)
            self.setMaximumHeight(260)
            self.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Fixed)
            self._phase = 0.0
            self._tick = 0
            self._assets_size: Optional[Tuple[int, int]] = None
            self._mask = None
            self._mask_alpha = None
            self._glow_p_alpha = None
            self._glow_r_alpha = None
            self._twinkles: list[Tuple[int, int]] = []
            self._wave_frames: list = []
            self._timer = QTimer(self)
            self._timer.timeout.connect(self._on_tick)
            self._timer.start(50)

        def _on_tick(self) -> None:
            self._tick += 1
            self._phase = (self._phase + 0.05) % 100
            self.update()

        def resizeEvent(self, event) -> None:
            super().resizeEvent(event)
            self._assets_size = None

        def _build_assets(self, w: int, h: int) -> None:
            if not PIL_AVAILABLE:
                return
            lines = LOGO_ASCII.strip("\n").splitlines()
            n = len(lines)
            max_w = max(len(l) for l in lines)
            px = min((w - 60) // max_w, (h - 20) // n)
            px = max(2, px)
            block_w = max_w * px
            block_h = n * px
            off_x = (w - block_w) // 2
            off_y = (h - block_h) // 2
            mask = Image.new("RGBA", (w, h), (0, 0, 0, 0))
            draw = ImageDraw.Draw(mask)
            for i, line in enumerate(lines):
                for j, c in enumerate(line):
                    if c != " ":
                        x = off_x + j * px
                        y = off_y + i * px
                        draw.rectangle([x, y, x + px - 1, y + px - 1], fill=(255, 255, 255, 255))
            self._mask = mask
            self._mask_alpha = mask.split()[3]
            glow_p = mask.filter(ImageFilter.GaussianBlur(8))
            self._glow_p_alpha = glow_p.split()[3]
            glow_r = mask.filter(ImageFilter.GaussianBlur(20))
            self._glow_r_alpha = glow_r.split()[3]
            tw: list[Tuple[int, int]] = []
            alpha = self._mask_alpha
            for _ in range(120):
                for _ in range(40):
                    tx = random.randint(0, w - 1)
                    ty = random.randint(0, h - 1)
                    try:
                        if alpha.getpixel((tx, ty)) > 128:
                            tw.append((tx, ty))
                            break
                    except Exception:
                        break
            self._twinkles = tw
            self._wave_frames = []
            for i in range(16):
                wphase = (i / 16) * 2 * math.pi
                strip = Image.new("L", (w, 1))
                px_w = strip.load()
                for x in range(w):
                    px_w[x, 0] = int(150 + 105 * math.sin(x / 45 + wphase))
                self._wave_frames.append(strip.resize((w, h), _NEAREST))
            self._assets_size = (w, h)

        def paintEvent(self, event) -> None:
            painter = QPainter(self)
            w, h = self.width(), self.height()
            painter.fillRect(0, 0, w, h, QColor(*BG_ASCII))
            if not PIL_AVAILABLE or w < 50 or h < 50:
                painter.setPen(QColor(168, 85, 255))
                painter.setFont(QFont("Consolas", 14, QFont.Weight.Bold))
                painter.drawText(self.rect(), Qt.AlignmentFlag.AlignCenter, "LYE")
                painter.end()
                return
            if self._assets_size != (w, h):
                self._build_assets(w, h)
            if self._mask is None:
                painter.end()
                return

            frame = Image.new("RGBA", (w, h), BG_ASCII + (255,))

            pulse_r = 0.4 + 0.3 * math.sin(self._phase * 0.6 + 1.5)
            pulse_r_val = max(0, min(255, int(255 * pulse_r)))
            pulse_r_mask = Image.new("L", self._glow_r_alpha.size, pulse_r_val)
            glow_r = ImageChops.multiply(self._glow_r_alpha, pulse_r_mask)
            glow_r_col = Image.new("RGBA", (w, h), (255, 26, 78, 255))
            glow_r_col.putalpha(glow_r)
            frame.alpha_composite(glow_r_col)

            pulse_p = 0.45 + 0.3 * math.sin(self._phase * 0.8)
            pulse_p_val = max(0, min(255, int(255 * pulse_p)))
            pulse_p_mask = Image.new("L", self._glow_p_alpha.size, pulse_p_val)
            glow_p = ImageChops.multiply(self._glow_p_alpha, pulse_p_mask)
            glow_p_col = Image.new("RGBA", (w, h), (168, 85, 255, 255))
            glow_p_col.putalpha(glow_p)
            frame.alpha_composite(glow_p_col)

            strip = Image.new("RGBA", (1, h))
            px_data = strip.load()
            for y in range(h):
                t = (y / max(1, h)) + self._phase * 0.1
                col = grad_rgb(t % 1.0)
                px_data[0, y] = col + (255,)
            grad = strip.resize((w, h), _NEAREST)

            if self._wave_frames:
                wave_idx = int(self._tick / 2) % len(self._wave_frames)
                wave_alpha = ImageChops.multiply(self._mask_alpha, self._wave_frames[wave_idx])
                grad.putalpha(wave_alpha)
            else:
                grad.putalpha(self._mask_alpha)
            frame.alpha_composite(grad)

            scan_y = int((self._phase * 18) % h)
            for offset in range(0, 50, 2):
                yy = scan_y - offset
                if 0 <= yy < h:
                    alpha_s = int(220 * (1 - offset / 50))
                    if alpha_s > 0:
                        line = Image.new("RGBA", (w, 2), (255, 180, 210, alpha_s))
                        frame.alpha_composite(line, (0, yy))

            if self._twinkles:
                draw = ImageDraw.Draw(frame, "RGBA")
                for i, (tx, ty) in enumerate(self._twinkles):
                    life = (self._tick + i * 7) % 60
                    if life < 20:
                        if life < 10:
                            r = int(1 + life * 0.5)
                        else:
                            r = int(1 + (20 - life) * 0.5)
                        a = int(255 * (1 - life / 20))
                        draw.ellipse([tx - r, ty - r, tx + r, ty + r], fill=(255, 210, 235, a))

            data = frame.tobytes("raw", "RGBA")
            qimg = QImage(data, w, h, w * 4, QImage.Format.Format_RGBA8888).copy()
            painter.drawImage(0, 0, qimg)
            painter.end()

    class KickBotGUI(QMainWindow):
        def __init__(self):
            super().__init__()
            self.bot_thread = None
            self.log_queue = Queue()
            self.auto_settings_enabled = True
            self._discord_opened = False
            self.init_ui()
            self.apply_modern_styles()
            self.toggle_auto_settings(Qt.CheckState.Checked.value)
            self.log_timer = QTimer()
            self.log_timer.timeout.connect(self.update_logs)
            self.log_timer.start(100)

        def showEvent(self, event):
            super().showEvent(event)
            if not self._discord_opened:
                self._discord_opened = True
                QTimer.singleShot(400, self._open_discord)

        def _open_discord(self):
            try:
                QDesktopServices.openUrl(QUrl(DISCORD_URL))
            except Exception:
                pass

        def init_ui(self):
            self.setWindowTitle("Kick LightYourEyes")
            self.setGeometry(100, 100, 1300, 1050)
            self.setMinimumSize(1100, 950)
            central = QWidget()
            self.setCentralWidget(central)
            layout = QVBoxLayout(central)
            layout.setSpacing(12)
            layout.setContentsMargins(20, 20, 20, 20)

            header = self.create_header()
            layout.addWidget(header)

            self.ascii_widget = ASCIILogoWidget(self)
            layout.addWidget(self.ascii_widget)

            control_group = QGroupBox()
            control_group.setObjectName("panel")
            control_layout = QHBoxLayout()
            control_layout.setSpacing(12)
            control_layout.setContentsMargins(20, 16, 20, 16)

            input_container = QVBoxLayout()
            input_container.setSpacing(4)
            channel_label = QLabel("Canal")
            channel_label.setObjectName("inputLabel")
            self.channel_input = QLineEdit()
            self.channel_input.setPlaceholderText("Nombre del canal")
            self.channel_input.setMinimumWidth(220)
            self.channel_input.setMinimumHeight(36)
            self.channel_input.setObjectName("input")
            input_container.addWidget(channel_label)
            input_container.addWidget(self.channel_input)

            viewers_container = QVBoxLayout()
            viewers_container.setSpacing(4)
            viewers_label = QLabel("Viewers Objetivo")
            viewers_label.setObjectName("inputLabel")
            self.viewers_spin = QSpinBox()
            self.viewers_spin.setRange(1, 10000)
            self.viewers_spin.setValue(1000)
            self.viewers_spin.setMinimumHeight(36)
            self.viewers_spin.setObjectName("input")
            viewers_container.addWidget(viewers_label)
            viewers_container.addWidget(self.viewers_spin)
            self.viewers_spin.valueChanged.connect(self.viewers_changed)

            control_layout.addLayout(input_container)
            control_layout.addLayout(viewers_container)
            control_layout.addStretch()

            self.start_btn = QPushButton("Iniciar Bot")
            self.start_btn.setMinimumSize(140, 44)
            self.start_btn.setObjectName("startButton")
            self.start_btn.setCursor(Qt.CursorShape.PointingHandCursor)
            self.start_btn.clicked.connect(self.start_bot)

            self.stop_btn = QPushButton("Detener Bot")
            self.stop_btn.setMinimumSize(140, 44)
            self.stop_btn.setObjectName("stopButton")
            self.stop_btn.setCursor(Qt.CursorShape.PointingHandCursor)
            self.stop_btn.clicked.connect(self.stop_bot)
            self.stop_btn.setEnabled(False)

            control_layout.addWidget(self.start_btn)
            control_layout.addWidget(self.stop_btn)
            control_group.setLayout(control_layout)

            stats_group = QGroupBox()
            stats_group.setObjectName("panel")
            stats_layout = QHBoxLayout()
            stats_layout.setSpacing(24)
            stats_layout.setContentsMargins(20, 16, 20, 16)

            self.active_label = self.create_stat_widget("Activo", "0", "#00ff88")
            self.total_label = self.create_stat_widget("Total", "0", "#a855ff")
            self.failures_label = self.create_stat_widget("Fallos", "0", "#ff1a4e")
            self.retries_label = self.create_stat_widget("Reintentos", "0", "#ffcc00")

            stats_layout.addWidget(self.active_label)
            stats_layout.addWidget(self.total_label)
            stats_layout.addWidget(self.failures_label)
            stats_layout.addWidget(self.retries_label)
            stats_layout.addStretch()

            self.auto_settings_check = QCheckBox("Ajustes Automáticos")
            self.auto_settings_check.setObjectName("autoCheck")
            self.auto_settings_check.setChecked(True)
            self.auto_settings_check.stateChanged.connect(self.toggle_auto_settings)
            stats_layout.addWidget(self.auto_settings_check)
            stats_group.setLayout(stats_layout)

            tabs = QTabWidget()
            tabs.setObjectName("tabs")

            basic_tab = QWidget()
            basic_tab.setObjectName("tabContent")
            basic_layout = QVBoxLayout(basic_tab)
            basic_layout.setSpacing(16)
            basic_layout.setContentsMargins(20, 20, 20, 20)

            self.proxyless_check = QCheckBox("Modo Sin Proxy")
            self.proxyless_check.setObjectName("checkbox")
            self.proxyless_check.stateChanged.connect(self.toggle_proxy_input)
            basic_layout.addWidget(self.proxyless_check)

            self.proxy_container = QWidget()
            proxy_container_layout = QVBoxLayout(self.proxy_container)
            proxy_container_layout.setSpacing(4)
            proxy_container_layout.setContentsMargins(0, 8, 0, 0)

            proxy_label = QLabel("Archivo de Proxy")
            proxy_label.setObjectName("inputLabel")
            self.proxy_input = QLineEdit("proxy.txt")
            self.proxy_input.setMinimumHeight(36)
            self.proxy_input.setObjectName("input")

            proxy_btn = QPushButton("Buscar")
            proxy_btn.setMinimumHeight(36)
            proxy_btn.setObjectName("secondaryButton")
            proxy_btn.setCursor(Qt.CursorShape.PointingHandCursor)
            proxy_btn.clicked.connect(self.select_proxy_file)

            proxy_container_layout.addWidget(proxy_label)
            proxy_input_row = QHBoxLayout()
            proxy_input_row.addWidget(self.proxy_input, 1)
            proxy_input_row.addWidget(proxy_btn)
            proxy_container_layout.addLayout(proxy_input_row)
            basic_layout.addWidget(self.proxy_container)

            settings_row = QHBoxLayout()
            settings_row.setSpacing(16)

            conc_col = QVBoxLayout()
            conc_col.setSpacing(4)
            conc_label = QLabel("Máximo Concurrente")
            conc_label.setObjectName("inputLabel")
            self.max_concurrent_spin = QSpinBox()
            self.max_concurrent_spin.setRange(0, 10000)
            self.max_concurrent_spin.setValue(0)
            self.max_concurrent_spin.setMinimumHeight(36)
            self.max_concurrent_spin.setObjectName("input")
            self.max_concurrent_spin.setSpecialValueText("Auto")
            conc_col.addWidget(conc_label)
            conc_col.addWidget(self.max_concurrent_spin)

            permits_col = QVBoxLayout()
            permits_col.setSpacing(4)
            permits_label = QLabel("Conexiones por Proxy")
            permits_label.setObjectName("inputLabel")
            self.proxy_permits_spin = QSpinBox()
            self.proxy_permits_spin.setRange(1, 100)
            self.proxy_permits_spin.setValue(1)
            self.proxy_permits_spin.setMinimumHeight(36)
            self.proxy_permits_spin.setObjectName("input")
            permits_col.addWidget(permits_label)
            permits_col.addWidget(self.proxy_permits_spin)

            settings_row.addLayout(conc_col, 1)
            settings_row.addLayout(permits_col, 1)
            basic_layout.addLayout(settings_row)
            basic_layout.addStretch()
            tabs.addTab(basic_tab, "Configuración")

            advanced_tab = QWidget()
            advanced_tab.setObjectName("tabContent")
            advanced_layout = QVBoxLayout(advanced_tab)
            advanced_layout.setSpacing(16)
            advanced_layout.setContentsMargins(20, 20, 20, 20)

            row1 = QHBoxLayout()
            row1.setSpacing(16)
            gate_col = QVBoxLayout()
            gate_col.setSpacing(4)
            gate_label = QLabel("HTTP Gate")
            gate_label.setObjectName("inputLabel")
            self.http_gate_spin = QSpinBox()
            self.http_gate_spin.setRange(0, 10000)
            self.http_gate_spin.setValue(0)
            self.http_gate_spin.setMinimumHeight(36)
            self.http_gate_spin.setObjectName("input")
            self.http_gate_spin.setSpecialValueText("Auto")
            gate_col.addWidget(gate_label)
            gate_col.addWidget(self.http_gate_spin)

            rps_col = QVBoxLayout()
            rps_col.setSpacing(4)
            rps_label = QLabel("HTTP RPS")
            rps_label.setObjectName("inputLabel")
            self.http_rps_spin = QDoubleSpinBox()
            self.http_rps_spin.setRange(0, 1000)
            self.http_rps_spin.setValue(150)
            self.http_rps_spin.setMinimumHeight(36)
            self.http_rps_spin.setObjectName("input")
            self.http_rps_spin.setSpecialValueText("Ilimitado")
            rps_col.addWidget(rps_label)
            rps_col.addWidget(self.http_rps_spin)
            row1.addLayout(gate_col, 1)
            row1.addLayout(rps_col, 1)
            advanced_layout.addLayout(row1)

            row2 = QHBoxLayout()
            row2.setSpacing(16)
            cool_col = QVBoxLayout()
            cool_col.setSpacing(4)
            cool_label = QLabel("Enfriamiento Proxy (s)")
            cool_label.setObjectName("inputLabel")
            self.proxy_cooldown_spin = QDoubleSpinBox()
            self.proxy_cooldown_spin.setRange(0, 300)
            self.proxy_cooldown_spin.setValue(45)
            self.proxy_cooldown_spin.setMinimumHeight(36)
            self.proxy_cooldown_spin.setObjectName("input")
            cool_col.addWidget(cool_label)
            cool_col.addWidget(self.proxy_cooldown_spin)

            status_col = QVBoxLayout()
            status_col.setSpacing(4)
            status_label = QLabel("Intervalo Status (s)")
            status_label.setObjectName("inputLabel")
            self.status_interval_spin = QDoubleSpinBox()
            self.status_interval_spin.setRange(5, 300)
            self.status_interval_spin.setValue(45)
            self.status_interval_spin.setMinimumHeight(36)
            self.status_interval_spin.setObjectName("input")
            status_col.addWidget(status_label)
            status_col.addWidget(self.status_interval_spin)
            row2.addLayout(cool_col, 1)
            row2.addLayout(status_col, 1)
            advanced_layout.addLayout(row2)

            row3 = QHBoxLayout()
            row3.setSpacing(16)
            ka_min_col = QVBoxLayout()
            ka_min_col.setSpacing(4)
            ka_min_label = QLabel("Keepalive Min (s)")
            ka_min_label.setObjectName("inputLabel")
            self.keepalive_min_spin = QDoubleSpinBox()
            self.keepalive_min_spin.setRange(1.0, 120.0)
            self.keepalive_min_spin.setSingleStep(0.5)
            self.keepalive_min_spin.setValue(13.0)
            self.keepalive_min_spin.setMinimumHeight(36)
            self.keepalive_min_spin.setObjectName("input")
            ka_min_col.addWidget(ka_min_label)
            ka_min_col.addWidget(self.keepalive_min_spin)

            ka_max_col = QVBoxLayout()
            ka_max_col.setSpacing(4)
            ka_max_label = QLabel("Keepalive Max (s)")
            ka_max_label.setObjectName("inputLabel")
            self.keepalive_max_spin = QDoubleSpinBox()
            self.keepalive_max_spin.setRange(1.0, 120.0)
            self.keepalive_max_spin.setSingleStep(0.5)
            self.keepalive_max_spin.setValue(21.0)
            self.keepalive_max_spin.setMinimumHeight(36)
            self.keepalive_max_spin.setObjectName("input")
            ka_max_col.addWidget(ka_max_label)
            ka_max_col.addWidget(self.keepalive_max_spin)

            ping_col = QVBoxLayout()
            ping_col.setSpacing(4)
            ping_label = QLabel("Ping Period (msg)")
            ping_label.setObjectName("inputLabel")
            self.ping_period_spin = QSpinBox()
            self.ping_period_spin.setRange(1, 100)
            self.ping_period_spin.setValue(6)
            self.ping_period_spin.setMinimumHeight(36)
            self.ping_period_spin.setObjectName("input")
            ping_col.addWidget(ping_label)
            ping_col.addWidget(self.ping_period_spin)

            row3.addLayout(ka_min_col, 1)
            row3.addLayout(ka_max_col, 1)
            row3.addLayout(ping_col, 1)
            advanced_layout.addLayout(row3)

            row4 = QHBoxLayout()
            row4.setSpacing(16)
            rt_min_col = QVBoxLayout()
            rt_min_col.setSpacing(4)
            rt_min_label = QLabel("Retry Min (s)")
            rt_min_label.setObjectName("inputLabel")
            self.retry_min_spin = QDoubleSpinBox()
            self.retry_min_spin.setRange(0.0, 60.0)
            self.retry_min_spin.setSingleStep(0.5)
            self.retry_min_spin.setValue(2.0)
            self.retry_min_spin.setMinimumHeight(36)
            self.retry_min_spin.setObjectName("input")
            rt_min_col.addWidget(rt_min_label)
            rt_min_col.addWidget(self.retry_min_spin)

            rt_max_col = QVBoxLayout()
            rt_max_col.setSpacing(4)
            rt_max_label = QLabel("Retry Max (s)")
            rt_max_label.setObjectName("inputLabel")
            self.retry_max_spin = QDoubleSpinBox()
            self.retry_max_spin.setRange(0.0, 60.0)
            self.retry_max_spin.setSingleStep(0.5)
            self.retry_max_spin.setValue(6.0)
            self.retry_max_spin.setMinimumHeight(36)
            self.retry_max_spin.setObjectName("input")
            rt_max_col.addWidget(rt_max_label)
            rt_max_col.addWidget(self.retry_max_spin)

            rmp_min_col = QVBoxLayout()
            rmp_min_col.setSpacing(4)
            rmp_min_label = QLabel("Ramp Min (s)")
            rmp_min_label.setObjectName("inputLabel")
            self.ramp_min_spin = QDoubleSpinBox()
            self.ramp_min_spin.setRange(0.0, 30.0)
            self.ramp_min_spin.setSingleStep(0.5)
            self.ramp_min_spin.setValue(2.0)
            self.ramp_min_spin.setMinimumHeight(36)
            self.ramp_min_spin.setObjectName("input")
            rmp_min_col.addWidget(rmp_min_label)
            rmp_min_col.addWidget(self.ramp_min_spin)

            rmp_max_col = QVBoxLayout()
            rmp_max_col.setSpacing(4)
            rmp_max_label = QLabel("Ramp Max (s)")
            rmp_max_label.setObjectName("inputLabel")
            self.ramp_max_spin = QDoubleSpinBox()
            self.ramp_max_spin.setRange(0.0, 30.0)
            self.ramp_max_spin.setSingleStep(0.5)
            self.ramp_max_spin.setValue(4.5)
            self.ramp_max_spin.setMinimumHeight(36)
            self.ramp_max_spin.setObjectName("input")
            rmp_max_col.addWidget(rmp_max_label)
            rmp_max_col.addWidget(self.ramp_max_spin)

            row4.addLayout(rt_min_col, 1)
            row4.addLayout(rt_max_col, 1)
            row4.addLayout(rmp_min_col, 1)
            row4.addLayout(rmp_max_col, 1)
            advanced_layout.addLayout(row4)
            advanced_layout.addStretch()
            tabs.addTab(advanced_tab, "Avanzado")

            log_group = QGroupBox()
            log_group.setObjectName("panel")
            log_layout = QVBoxLayout()
            log_layout.setContentsMargins(0, 0, 0, 0)
            log_header = QLabel("Registro del Sistema")
            log_header.setObjectName("logHeader")
            log_header.setContentsMargins(16, 12, 16, 8)
            self.log_text = QTextEdit()
            self.log_text.setReadOnly(True)
            self.log_text.setFont(QFont("Consolas", 9))
            self.log_text.document().setMaximumBlockCount(1000)
            self.log_text.setObjectName("logText")
            log_layout.addWidget(log_header)
            log_layout.addWidget(self.log_text)
            log_group.setLayout(log_layout)

            layout.addWidget(control_group)
            layout.addWidget(stats_group)
            layout.addWidget(tabs)
            layout.addWidget(log_group, stretch=1)

        def create_header(self):
            header = QWidget()
            header.setObjectName("header")
            header_layout = QHBoxLayout(header)
            header_layout.setContentsMargins(0, 0, 0, 0)
            header_layout.setSpacing(16)
            title = QLabel("Kick LightYourEyes")
            title.setObjectName("headerTitle")
            header_layout.addWidget(title)
            header_layout.addStretch()
            discord_btn = QPushButton(DISCORD_URL)
            discord_btn.setObjectName("discordButton")
            discord_btn.setCursor(Qt.CursorShape.PointingHandCursor)
            discord_btn.setToolTip("Abrir Discord")
            discord_btn.clicked.connect(self._open_discord)
            header_layout.addWidget(discord_btn)
            author = QLabel("@downasher")
            author.setObjectName("authorLabel")
            header_layout.addWidget(author)
            return header

        def create_stat_widget(self, label_text, value, color):
            container = QWidget()
            container.setObjectName("statWidget")
            layout = QVBoxLayout(container)
            layout.setSpacing(4)
            layout.setContentsMargins(0, 0, 0, 0)
            label = QLabel(label_text)
            label.setObjectName("statLabel")
            value_label = QLabel(value)
            value_label.setObjectName("statValue")
            value_label.setStyleSheet(f"color: {color};")
            layout.addWidget(label)
            layout.addWidget(value_label)
            container.value_label = value_label
            return container

        def apply_modern_styles(self):
            self.setStyleSheet("""
                QMainWindow { background-color: #1e1e1e; }
                QWidget#tabContent { background-color: transparent; }
                QGroupBox {
                    border: none;
                    background-color: #262626;
                    border-radius: 4px;
                    padding: 0;
                }
                QGroupBox#panel { border: 1px solid #3a3a3a; }
                QWidget#header { background-color: transparent; padding: 0 0 8px 0; }
                QLabel#headerTitle {
                    font-size: 26px; font-weight: 700; color: #e0c0ff;
                    letter-spacing: 1px; font-family: Consolas;
                }
                QLabel#authorLabel {
                    font-size: 12px; color: #a855ff;
                    font-family: Consolas; font-weight: 600;
                }
                QPushButton#discordButton {
                    background-color: #2a2a2a; color: #c47aff;
                    border: 1px solid #6b2fff; border-radius: 4px;
                    padding: 6px 14px; font-family: Consolas;
                    font-size: 12px; font-weight: 600;
                }
                QPushButton#discordButton:hover {
                    background-color: #333333; color: #e0c0ff;
                    border: 1px solid #a855ff;
                }
                QLabel#inputLabel {
                    font-size: 11px; font-weight: 600; color: #b8a8d8;
                    letter-spacing: 0.5px; font-family: Consolas;
                }
                QLabel#logHeader {
                    font-size: 12px; font-weight: 700; color: #e0c0ff;
                    background-color: transparent; font-family: Consolas;
                    letter-spacing: 1px;
                }
                QWidget#statWidget { background-color: transparent; }
                QLabel#statLabel {
                    font-size: 11px; font-weight: 600; color: #b8a8d8;
                    letter-spacing: 0.5px; font-family: Consolas;
                }
                QLabel#statValue {
                    font-size: 26px; font-weight: 700;
                    letter-spacing: -1px; font-family: Consolas;
                }
                QLineEdit#input, QSpinBox#input, QDoubleSpinBox#input {
                    background-color: #141414; border: 1px solid #6b2fff;
                    border-radius: 3px; padding: 8px 12px; color: #f0eafa;
                    font-size: 13px; font-family: Consolas;
                    selection-background-color: #a855ff;
                }
                QLineEdit#input:focus, QSpinBox#input:focus, QDoubleSpinBox#input:focus {
                    border: 1px solid #e0c0ff; background-color: #1a1a1a;
                }
                QLineEdit#input:hover, QSpinBox#input:hover, QDoubleSpinBox#input:hover {
                    border: 1px solid #a855ff;
                }
                QLineEdit#input:disabled, QSpinBox#input:disabled, QDoubleSpinBox#input:disabled {
                    background-color: #1a1a1a; border: 1px solid #2f2f2f;
                    color: #6a6a6a;
                }
                QSpinBox#input::up-button, QDoubleSpinBox#input::up-button {
                    background-color: #2a2a2a; border: none; width: 20px;
                }
                QSpinBox#input::down-button, QDoubleSpinBox#input::down-button {
                    background-color: #2a2a2a; border: none; width: 20px;
                }
                QPushButton#startButton {
                    background-color: #107c10; color: #ffffff;
                    border: 1px solid #0e6b0e; border-radius: 4px;
                    font-size: 14px; font-weight: 700;
                    font-family: Consolas; padding: 0 24px;
                }
                QPushButton#startButton:hover { background-color: #0e6b0e; }
                QPushButton#startButton:pressed { background-color: #0c5a0c; }
                QPushButton#startButton:disabled {
                    background-color: #2a2a2a; color: #6a6a6a;
                    border: 1px solid #3a3a3a;
                }
                QPushButton#stopButton {
                    background-color: #e81123; color: #ffffff;
                    border: 1px solid #c50f1f; border-radius: 4px;
                    font-size: 14px; font-weight: 700;
                    font-family: Consolas; padding: 0 24px;
                }
                QPushButton#stopButton:hover { background-color: #c50f1f; }
                QPushButton#stopButton:pressed { background-color: #a80d1a; }
                QPushButton#stopButton:disabled {
                    background-color: #2a2a2a; color: #6a6a6a;
                    border: 1px solid #3a3a3a;
                }
                QPushButton#secondaryButton {
                    background-color: #2a2a2a; color: #f0eafa;
                    border: 1px solid #6b2fff; border-radius: 3px;
                    font-size: 12px; font-weight: 600;
                    font-family: Consolas; padding: 0 16px;
                }
                QPushButton#secondaryButton:hover {
                    background-color: #333333; border: 1px solid #a855ff;
                }
                QPushButton#secondaryButton:pressed { background-color: #1e1e1e; }
                QCheckBox#checkbox, QCheckBox#autoCheck {
                    color: #d8cef0; font-size: 13px; spacing: 8px;
                    font-family: Consolas;
                }
                QCheckBox#checkbox::indicator, QCheckBox#autoCheck::indicator {
                    width: 18px; height: 18px; border-radius: 3px;
                    border: 1px solid #6b2fff; background-color: #141414;
                }
                QCheckBox#checkbox::indicator:hover, QCheckBox#autoCheck::indicator:hover {
                    border: 1px solid #a855ff;
                }
                QCheckBox#checkbox::indicator:checked, QCheckBox#autoCheck::indicator:checked {
                    background-color: #a855ff; border: 1px solid #a855ff;
                }
                QTabWidget#tabs::pane {
                    border: 1px solid #3a3a3a; border-radius: 4px;
                    background-color: #262626; top: -1px;
                }
                QTabWidget#tabs QTabBar::tab {
                    background-color: transparent; color: #a68fd0;
                    padding: 10px 22px; margin-right: 4px; border: none;
                    border-top-left-radius: 4px; border-top-right-radius: 4px;
                    font-size: 12px; font-weight: 600; font-family: Consolas;
                }
                QTabWidget#tabs QTabBar::tab:hover {
                    color: #e0c0ff; background-color: #333333;
                }
                QTabWidget#tabs QTabBar::tab:selected {
                    color: #e0c0ff; background-color: #262626;
                    border-bottom: 2px solid #a855ff;
                }
                QTextEdit#logText {
                    background-color: #141414; border: none;
                    border-radius: 0 0 4px 4px; color: #c47aff;
                    padding: 12px; font-family: Consolas;
                    selection-background-color: #a855ff;
                }
                QScrollBar:vertical {
                    background-color: #141414; width: 12px; border-radius: 6px;
                }
                QScrollBar::handle:vertical {
                    background-color: #3a3a3a; border-radius: 6px;
                    min-height: 30px;
                }
                QScrollBar::handle:vertical:hover { background-color: #a855ff; }
                QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical { height: 0px; }
                QScrollBar:horizontal {
                    background-color: #141414; height: 12px; border-radius: 6px;
                }
                QScrollBar::handle:horizontal {
                    background-color: #3a3a3a; border-radius: 6px;
                    min-width: 30px;
                }
                QScrollBar::handle:horizontal:hover { background-color: #a855ff; }
                QScrollBar::add-line:horizontal, QScrollBar::sub-line:horizontal { width: 0px; }
            """)

        def select_proxy_file(self):
            file_path, _ = QFileDialog.getOpenFileName(self, "Seleccionar archivo de proxy", "", "Archivos de texto (*.txt)")
            if file_path:
                self.proxy_input.setText(file_path)

        def toggle_proxy_input(self, state):
            if state == Qt.CheckState.Checked.value:
                self.proxy_container.setVisible(False)
            else:
                self.proxy_container.setVisible(True)

        def toggle_auto_settings(self, state):
            checked = state == Qt.CheckState.Checked.value
            self.auto_settings_enabled = checked
            auto_spins = [
                self.max_concurrent_spin, self.proxy_permits_spin, self.http_gate_spin,
                self.http_rps_spin, self.proxy_cooldown_spin, self.status_interval_spin,
                self.keepalive_min_spin, self.keepalive_max_spin, self.ping_period_spin,
                self.retry_min_spin, self.retry_max_spin, self.ramp_min_spin, self.ramp_max_spin,
            ]
            for spin in auto_spins:
                spin.setEnabled(not checked)
            if checked:
                self.apply_auto_settings()

        def apply_auto_settings(self):
            goal = self.viewers_spin.value()
            self.max_concurrent_spin.setValue(0)
            self.proxy_permits_spin.setValue(10)
            base_gate = (goal // 150) or 1
            self.http_gate_spin.setValue(min(goal, max(80, base_gate)))
            self.http_rps_spin.setValue(min(90.0, max(25.0, goal / 800.0)))
            self.proxy_cooldown_spin.setValue(45)
            self.status_interval_spin.setValue(45)
            self.keepalive_min_spin.setValue(13.0)
            self.keepalive_max_spin.setValue(21.0)
            self.ping_period_spin.setValue(6)
            self.retry_min_spin.setValue(2.0)
            self.retry_max_spin.setValue(6.0)
            self.ramp_min_spin.setValue(2.0)
            self.ramp_max_spin.setValue(4.5)

        def viewers_changed(self, value):
            if self.auto_settings_enabled:
                self.apply_auto_settings()

        def start_bot(self):
            if not self.channel_input.text().strip():
                self.log_text.append("<span style='color: #ff1a4e;'>ERROR: el nombre del canal no puede estar vacío</span>")
                return
            proxy_file = "" if self.proxyless_check.isChecked() else self.proxy_input.text()
            self.start_btn.setEnabled(False)
            self.stop_btn.setEnabled(True)
            self.log_text.clear()
            self.log_text.append("<span style='color: #a855ff;'>━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━</span>")
            self.log_text.append("<span style='color: #e0c0ff; font-weight: 700;'>KICK LIGHTYOUREYES</span>")
            self.log_text.append("<span style='color: #a68fd0;'>Iniciando sistema...</span>")
            self.log_text.append("<span style='color: #a855ff;'>━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━</span>")
            self.log_text.append("")

            settings = Settings(
                channel=self.channel_input.text().strip().lower(),
                viewer_goal=self.viewers_spin.value(),
                max_concurrent=self.max_concurrent_spin.value() if self.max_concurrent_spin.value() > 0 else None,
                proxy_file=proxy_file,
                client_token=DEFAULT_CLIENT_TOKEN,
                proxy_permits=self.proxy_permits_spin.value(),
                keepalive_range=(self.keepalive_min_spin.value(), self.keepalive_max_spin.value()),
                ping_period=self.ping_period_spin.value(),
                retry_delay_range=(self.retry_min_spin.value(), self.retry_max_spin.value()),
                ramp_delay_range=(self.ramp_min_spin.value(), self.ramp_max_spin.value()),
                auto_start=True,
                proxy_cooldown=self.proxy_cooldown_spin.value(),
                status_interval=self.status_interval_spin.value(),
                verbose=False,
                http_gate=self.http_gate_spin.value() if self.http_gate_spin.value() > 0 else None,
                http_rps=self.http_rps_spin.value() if self.http_rps_spin.value() > 0 else None,
                log_queue=self.log_queue,
            )
            configure_logging(settings)
            self.bot_thread = BotThread(settings)
            self.bot_thread.log_signal.connect(self.append_log)
            self.bot_thread.stats_signal.connect(self.update_stats)
            self.bot_thread.finished_signal.connect(self.on_bot_finished)
            self.bot_thread.start()
            mode = "Sin Proxy" if self.proxyless_check.isChecked() else "Con Proxy"
            self.log_text.append(f"<span style='color: #00ff88;'>✓ Bot iniciado ({mode})</span>")
            self.log_text.append("")

        def stop_bot(self):
            if self.bot_thread:
                self.log_text.append("")
                self.log_text.append("<span style='color: #ffcc00;'>⏸ Enviando señal de parada...</span>")
                self.bot_thread.stop()
                self.stop_btn.setEnabled(False)

        def on_bot_finished(self):
            self.start_btn.setEnabled(True)
            self.stop_btn.setEnabled(False)
            self.log_text.append("")
            self.log_text.append("<span style='color: #a855ff;'>━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━</span>")
            self.log_text.append("<span style='color: #00ff88;'>✓ Bot detenido correctamente</span>")
            self.log_text.append("<span style='color: #a855ff;'>━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━</span>")

        def append_log(self, message: str):
            self.log_text.append(message)

        def update_logs(self):
            while True:
                try:
                    log_msg = self.log_queue.get_nowait()
                except Empty:
                    break
                if "ERROR" in log_msg or "failed" in log_msg:
                    log_msg = f"<span style='color: #ff1a4e;'>{log_msg}</span>"
                elif "WARNING" in log_msg:
                    log_msg = f"<span style='color: #ffcc00;'>{log_msg}</span>"
                elif "active=" in log_msg or "Status" in log_msg:
                    log_msg = f"<span style='color: #00ff88;'>{log_msg}</span>"
                self.log_text.append(log_msg)

        def update_stats(self, snapshot):
            self.active_label.value_label.setText(str(snapshot.active))
            self.total_label.value_label.setText(str(snapshot.total))
            self.failures_label.value_label.setText(str(snapshot.failures))
            self.retries_label.value_label.setText(str(snapshot.retries))


def main() -> None:
    if GUI_AVAILABLE and (len(sys.argv) == 1 or "--gui" in sys.argv):
        app = QApplication(sys.argv)
        app.setStyle("Fusion")
        palette = QPalette()
        palette.setColor(QPalette.ColorRole.Window, QColor(30, 30, 30))
        palette.setColor(QPalette.ColorRole.WindowText, QColor(240, 234, 250))
        palette.setColor(QPalette.ColorRole.Base, QColor(20, 20, 20))
        palette.setColor(QPalette.ColorRole.AlternateBase, QColor(38, 38, 38))
        palette.setColor(QPalette.ColorRole.Text, QColor(240, 234, 250))
        palette.setColor(QPalette.ColorRole.Button, QColor(42, 42, 42))
        palette.setColor(QPalette.ColorRole.ButtonText, QColor(240, 234, 250))
        palette.setColor(QPalette.ColorRole.Highlight, QColor(168, 85, 255))
        palette.setColor(QPalette.ColorRole.HighlightedText, QColor(255, 255, 255))
        app.setPalette(palette)
        window = KickBotGUI()
        window.show()
        sys.exit(app.exec())
    else:
        args = parse_args()
        settings = build_settings(args)
        configure_logging(settings)
        try:
            asyncio.run(run_bot(settings))
        except KeyboardInterrupt:
            print("\nCTRL+C caught, exiting...")


if __name__ == "__main__":
    main()
