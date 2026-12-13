"""Public solver and certificate replay API. No web dependencies."""

import math
import time
from threading import Event

from ..solver import rational
from .bounds import outward, replay, search
from .exact import exact
from .geometry import inspect
from .inputs import expression, normalize, read_vertices
from .numerical import FAMILIES, numerical, scores

SCHEMA = "vibemath/mo352563/1"
SWEEP_SCHEMA = SCHEMA + "/heights"
EXAMPLE = [["0", "0"], ["10", "0"], ["4.2", "6.7"]]


class Cancelled(Exception):
    pass


class Runtime:
    def __init__(self, seconds, progress=None, cancel=None):
        if not math.isfinite(seconds) or not 0.01 <= seconds <= 86400:
            raise ValueError("Time limit must be between 0.01 and 86400 seconds.")
        self.start = time.monotonic()
        self.seconds = seconds
        self.progress = progress or (lambda **kwargs: None)
        self.cancel = cancel or Event()

    def remaining(self):
        return self.seconds - (time.monotonic() - self.start)

    def check(self):
        if self.cancel.is_set():
            raise Cancelled("Stopped by request.")
        if self.remaining() <= 0:
            raise TimeoutError("Time limit reached. No solution was substituted.")


def solve(
    vertices=EXAMPLE,
    *,
    mode="fast",
    gap="1e-6",
    budget=5000,
    seconds=60,
    strategy=None,
    preview=False,
    all_faces=False,
    progress=None,
    cancel=None,
):
    runtime = Runtime(float(seconds), progress, cancel)
    if mode not in ("fast", "interval", "exact"):
        raise ValueError("Choose fast, interval or exact.")
    if type(budget) is not int or not 24 <= budget <= 200000:
        raise ValueError("The box budget must be an integer between 24 and 200000.")
    if (preview or strategy) and mode != "fast":
        raise ValueError("A preview or individual strategy is only a numerical result.")
    if strategy and strategy not in FAMILIES:
        raise ValueError("Unknown strategy.")
    points, algebraic = read_vertices(vertices)
    vertices = [[str(x).strip() for x in p] for p in vertices]
    frame = normalize(points) if points is not None else None
    if mode == "exact":
        result = exact(
            vertices, frame, algebraic, runtime=runtime, budget=budget, all_faces=bool(all_faces)
        )
        result["evidence"] = "cas-exact"
    else:
        if not frame:
            raise ValueError(
                "Use Exact CAD for algebraic coordinates. This mode takes decimals or fractions."
            )
        if mode == "interval":
            if len(str(gap)) > 48 or not all(c in "0123456789eE+-./" for c in str(gap)):
                raise ValueError("Enter an absolute tolerance, such as 1e-6.")
            tolerance = rational(expression(gap))
            if not 0 < tolerance <= 1:
                raise ValueError("The absolute coverage tolerance must be in (0, 1].")
            w, cert = search(
                frame.tri,
                gap=tolerance,
                budget=budget,
                progress=runtime.progress,
                check=runtime.check,
            )
            result = inspect(frame, w)
            result.update(
                evidence="certified-interval",
                certificate={"kind": "bernstein", "cover": cert},
                outwardPercent=outward(cert["lower"], cert["upper"]),
                interval={
                    "lower": float(w.coverage),
                    "upper": float(rational(cert["upper"])),
                    "gap": float(rational(cert["gap"])),
                    "stop": cert["stop"],
                    "met": cert["met"],
                },
            )
        else:
            w, count = numerical(frame.tri, preview=preview, strategy=strategy, check=runtime.check)
            result = inspect(frame, w)
            result.pop("exact")  # A rational sample does not certify the optimum.
            result.update(
                evidence="numerical", evaluations=count, strategy=strategy, preview=preview
            )
    g = result["geometry"]
    t, h = g["triangle"][2]
    if min(h, g["area"], g["pieceArea"]) <= 0:
        raise ValueError("The area or height is outside the drawing range. Rescale the triangle.")
    result.update(
        schema=SCHEMA,
        input=vertices,
        mode=mode,
        strategies=dict(zip(FAMILIES, map(float, scores(t, h)))),
        seconds=time.monotonic() - runtime.start,
    )
    return result


def verify_export(report, *, seconds=300):
    """Replay the proof, including the CAD projection, from the original inputs."""
    if isinstance(report, dict) and report.get("schema") == SWEEP_SCHEMA:
        from .explore import verify_experiment

        return verify_experiment(report, seconds)
    if (
        not isinstance(report, dict)
        or report.get("schema") != SCHEMA
        or "certificate" not in report
    ):
        raise ValueError("A VibeMath interval or CAD solution export is required.")
    points, algebraic = read_vertices(report["input"])
    frame = normalize(points) if points is not None else None
    cert = report["certificate"]
    if cert["kind"] == "bernstein" and frame:
        w = replay(frame.tri, cert["cover"], check=Runtime(seconds).check)
        reproduced = inspect(frame, w)
        mode, evidence = "interval", "certified-interval"
        cover = cert["cover"]
        expected = {k: float(rational(cover[k])) for k in ("lower", "upper", "gap")}
        expected.update(met=cover["met"], stop=cover["stop"])
        if report["interval"] != expected or report["outwardPercent"] != outward(
            cover["lower"], cover["upper"]
        ):
            raise ValueError("Inconsistent interval display.")
    elif cert["kind"] == "bernstein-cad":
        if type(cert["allFaces"]) is not bool:
            raise ValueError("Invalid face calculation option.")
        reproduced = exact(
            report["input"],
            frame,
            algebraic,
            runtime=Runtime(seconds),
            budget=24,
            all_faces=cert["allFaces"],
            transcript=cert["cover"],
        )
        mode, evidence = "exact", "cas-exact"
        if reproduced["roots"] != report["roots"]:
            raise ValueError("Algebraic root mismatch.")
        if reproduced["strategySigns"] != report["strategySigns"]:
            raise ValueError("Exact strategy comparison mismatch.")
        for key, value in reproduced["cad"].items():
            if key != "kernel" and value != report["cad"][key]:
                raise ValueError(f"CAD replay mismatch in {key}.")
    else:
        raise ValueError("Unknown certificate type.")
    if (report["mode"], report["evidence"]) != (mode, evidence):
        raise ValueError("Mismatched evidence class.")
    for key in ("exact", "chart", "order", "faceStates", "contacts", "geometry"):
        if reproduced[key] != report[key]:
            raise ValueError(f"Replay mismatch in {key}.")
    return evidence
