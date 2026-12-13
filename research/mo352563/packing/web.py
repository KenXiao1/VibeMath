"""Local-only JSON API and static files. Long computations are cancellable jobs."""

import json
import secrets
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from threading import Event, Lock
from urllib.parse import parse_qs, urlsplit

from .engine import Cancelled, solve
from .exact import ComputationFailed, KernelUnavailable, kernel
from .explore import contact_maps, experiment, heatmap

ROOT = Path(__file__).resolve().parent
ASSETS = {"/" + p.name: p for p in (ROOT / "static").glob("*") if p.is_file()}
ASSETS.update(
    {
        "/": ROOT / "static/index.html",
        "/proof.md": ROOT.parent / "proof.md",
        "/mathematics.md": ROOT / "mathematics.md",
        "/verification.md": ROOT.parent / "verification.md",
        "/paper.pdf": ROOT.parent / "paper/paper.pdf",
    }
)
TYPES = {
    ".html": "text/html",
    ".css": "text/css",
    ".js": "text/javascript",
    ".svg": "image/svg+xml",
    ".pdf": "application/pdf",
    ".md": "text/plain; charset=utf-8",
    ".woff2": "font/woff2",
}


def computation(payload, update, cancel):
    sweep = payload.get("task") == "experiment"
    seconds = float(payload.get("seconds", 300 if sweep and payload.get("mode") == "exact" else 60))
    if not 0.1 <= seconds <= 3600:
        raise ValueError("Set a time limit from 0.1 to 3600 seconds.")
    if sweep:
        series = experiment(
            payload.get("t", "limit"),
            payload.get("mode", "fast"),
            payload.get("steps", 5),
            seconds=seconds,
            progress=update,
            cancel=cancel,
        )
        if series["mode"] == "exact":
            for r in series["reports"]:
                if cancel.is_set():
                    raise Cancelled()
                r["contactMaps"] = contact_maps(r)
        return series
    result = solve(
        payload["vertices"],
        mode=payload["mode"],
        gap=payload.get("gap", "1e-6"),
        budget=payload.get("budget", 5000),
        seconds=seconds,
        progress=update,
        cancel=cancel,
        all_faces=payload.get("allFaces", False),
        strategy=payload.get("strategy"),
        preview=bool(payload.get("preview", False)),
    )
    if result["mode"] == "exact" and not cancel.is_set():
        result["contactMaps"] = contact_maps(result)
    return result


class Jobs:
    def __init__(self):
        self.executor = ThreadPoolExecutor(max_workers=2)
        self.lock = Lock()
        self.data = {}

    def submit(self, payload):
        key, cancel = secrets.token_hex(16), Event()
        with self.lock:
            done = [
                k for k, (_, s) in self.data.items() if s["status"] not in ("queued", "running")
            ]
            for old in done[:-12]:
                self.data.pop(old)
            if len(self.data) >= 20:
                raise ValueError("Too many active jobs. Stop a job before retrying.")
            self.data[key] = (cancel, {"status": "queued"})

        def save(status, **fields):
            with self.lock:
                self.data[key] = (cancel, {"status": status, **fields})

        def run():
            try:
                if cancel.is_set():
                    raise Cancelled()
                save("running", stage="starting")
                result = computation(payload, lambda **kw: save("running", **kw), cancel)
                if cancel.is_set():
                    raise Cancelled()
                save("complete", result=result)
            except Cancelled:
                save("cancelled", message="Calculation stopped.")
            except TimeoutError as exc:
                save("timeout", message=str(exc))
            except KernelUnavailable as exc:
                save("unavailable", message=str(exc))
            except (ValueError, ArithmeticError, ComputationFailed) as exc:
                save("error", message=str(exc))
            except Exception:  # noqa: BLE001 - every worker failure must end its job
                import traceback

                traceback.print_exc()
                save("error", message="Computation failed. No result was accepted.")

        self.executor.submit(run)
        return key

    def get(self, key, stop=False):
        with self.lock:
            if key not in self.data:
                return None
            cancel, state = self.data[key]
            if stop:
                cancel.set()
                return {"status": "stopping"}
            return state

    def close(self):
        with self.lock:
            for cancel, _ in self.data.values():
                cancel.set()
        self.executor.shutdown(wait=True, cancel_futures=True)


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def send(self, body, content_type="application/json", status=200):
        if not isinstance(body, bytes):
            body = json.dumps(body, separators=(",", ":"), allow_nan=False).encode()
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.send_header(
            "Content-Security-Policy",
            "default-src 'self'; img-src 'self' data: blob:; style-src 'self' 'unsafe-inline'; frame-ancestors 'none'; object-src 'none'",
        )
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def dispatch(self):
        host = self.headers.get("Host", "").lower()
        if (
            host.split(":")[0] not in ("localhost", "127.0.0.1")
            or self.headers.get("Origin", f"http://{host}") != f"http://{host}"
        ):
            return self.send({"error": "Local origin required."}, status=403)
        parsed = urlsplit(self.path)
        path = parsed.path
        if self.command == "GET":
            if path in ASSETS and ASSETS[path].is_file():
                file = ASSETS[path]
                return self.send(file.read_bytes(), TYPES[file.suffix])
            if path == "/api/info":
                return self.send({"kernel": bool(kernel())})
            if path == "/api/heatmap":
                query = parse_qs(parsed.query)
                return self.send(
                    heatmap(
                        int(query.get("resolution", [80])[0]),
                        query.get("search", ["0"])[0] == "1",
                        query.get("focus", ["0"])[0] == "1",
                    )
                )
        if self.command in ("GET", "DELETE") and path.startswith("/api/jobs/"):
            state = self.server.jobs.get(path.split("/")[-1], self.command == "DELETE")
            if state is not None:
                return self.send(state)
        if self.command == "POST" and path in ("/api/jobs", "/api/solve"):
            n = int(self.headers.get("Content-Length", 0))
            if not 0 < n <= 8192 or self.headers.get_content_type() != "application/json":
                raise ValueError("Expected a small JSON request.")
            payload = json.loads(self.rfile.read(n), parse_float=str)
            if not isinstance(payload, dict):
                raise ValueError("Expected a JSON object.")
            if path == "/api/solve":
                if payload.get("mode") != "fast" or "task" in payload:
                    raise ValueError("Use a background job for interval and exact calculations.")
                return self.send(computation(payload, None, None))
            return self.send({"id": self.server.jobs.submit(payload)}, status=202)
        self.send({"error": "Unknown route."}, status=404)

    def handle_request(self):
        try:
            self.dispatch()
        except (BrokenPipeError, ConnectionResetError):
            pass
        except (ValueError, TypeError, KeyError, ArithmeticError, TimeoutError) as exc:
            self.send({"error": str(exc)}, status=400)

    do_GET = do_POST = do_DELETE = handle_request


def make_server(port=8765):
    server = ThreadingHTTPServer(("127.0.0.1", port), Handler)
    server.jobs = Jobs()
    return server


def serve(port=8765):
    with make_server(port) as server:
        print(f"VibeMath is running at http://127.0.0.1:{server.server_port}/", flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass
        finally:
            server.jobs.close()
