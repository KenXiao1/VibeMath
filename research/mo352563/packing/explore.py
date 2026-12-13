"""Reproducible shape-space grids and finite-height experiments."""

from decimal import Decimal, localcontext
from functools import lru_cache

import numpy as np

from ..solver import rational
from .bounds import outward
from .engine import SCHEMA, SWEEP_SCHEMA, Runtime, solve, verify_export
from .exact import ComputationFailed, KernelUnavailable
from .inputs import expression
from .numerical import FAMILIES, _values, scores, tilted

LIMIT_X = "1-(1+2*sqrt(2))/7"
EVIDENCE = {"fast": "numerical", "interval": "certified-interval", "exact": "cas-exact"}


def grid_search(t, h):
    """Independent two-direction grid per shape, with four strategy seeds."""
    s0, q0 = np.meshgrid(np.linspace(0, 1, 7), np.linspace(-1, 1, 13))
    ss, qq = s0.ravel()[None, :], q0.ravel()[None, :]
    vals = np.max(scores(t, h), axis=0)
    for j in range(0, len(t), 192):
        sl = slice(j, j + 192)
        for ch in range(12):
            values = _values(t[sl, None], h[sl, None], np.array([[ch]]), ss, qq)
            vals[sl] = np.maximum(vals[sl], np.max(values, axis=1))
    return np.maximum(vals, tilted(t, h, rounds=7)[1])


@lru_cache(maxsize=6)
def heatmap(resolution=80, search=False, focus=False):
    """Row j runs from bottom to top. Sample the exact rational cell centers."""
    if resolution not in (40, 80, 120):
        raise ValueError("Unsupported grid size.")
    nx, ny = resolution, resolution * 7 // 4
    i, j = np.meshgrid(np.arange(nx), np.arange(ny))
    # The focused view resamples [.4,.5] x [0,.175] at five times the
    # linear resolution. Compare h² <= t(2-t) over Z with a shared denominator.
    left, denominator = (8 * nx, 20 * nx) if focus else (0, 4 * nx)
    x, y = left + 2 * i + 1, 2 * j + 1
    keep = y * y <= x * (2 * denominator - x)
    t, h = x[keep] / denominator, y[keep] / denominator
    families = scores(t, h)
    layers = dict(zip(FAMILIES, families.tolist()))
    layers["best"] = np.max(families, axis=0).tolist()
    layers["winner"] = np.argmax(families, axis=0).tolist()
    if search:
        values = grid_search(t, h)
        layers["search"] = values.tolist()
        layers["gain"] = (values - np.max(families, axis=0)).tolist()
    return {
        "nx": nx,
        "ny": ny,
        "focus": focus,
        "left": left,
        "denominator": denominator,
        "index": np.flatnonzero(keep).tolist(),
        "layers": layers,
        "evidence": "numerical",
    }


def _row(report, k):
    def decimal(r):
        return Decimal(int(r.numerator)) / Decimal(int(r.denominator))

    coverage = report["geometry"]["coverage"]
    row = {"h": report["input"][2][1], "coverage": coverage, "strategies": report["strategies"]}
    if report["mode"] == "interval":
        cover = report["certificate"]["cover"]
        low, high = map(rational, (cover["lower"], cover["upper"]))
        row.update(
            bracket=outward(low, high, 11),
            boxes=cover["boxes"],
            met=cover["met"],
            gap=float(decimal(low) - k),
            upperGap=float(decimal(high) - k),
            lower=str(low),
            upper=str(high),
        )
    elif report["mode"] == "exact":
        root = report["roots"]["coverage"]
        low, high = map(rational, root["isolation"])
        # Never subtract two binary64 values near the limiting abscissa.
        # The midpoint supplies display decimals only. The exact algebraic
        # value and the complete isolating interval remain in the report.
        midpoint = decimal((low + high) / 2)
        gap = midpoint - k
        row.update(
            degree=len(root["coefficients"]) - 1,
            matchingStrategies=[name for name in FAMILIES if report["strategySigns"][name] == 0],
            percent=f"{midpoint * 100:.16f}",
            gap=float(gap),
            scaledGap=float(gap / Decimal(row["h"]) ** 2),
        )
    else:
        row["gap"] = coverage - float(k)
    return row


def verify_experiment(data, seconds):
    """Each certified row contains a complete, independently replayable report."""
    timer = Runtime(seconds)
    mode = data.get("mode")
    if mode not in ("interval", "exact") or data.get("evidence") != EVIDENCE[mode]:
        raise ValueError("Only an interval sweep or an exact CAD sweep has certificates.")
    reports, rows, t = data["reports"], data["rows"], data["t"]
    steps, stop = data["steps"], data["stop"]
    if (
        not isinstance(reports, list)
        or not isinstance(rows, list)
        or type(steps) is not int
        or not 2 <= steps <= 8
        or not 1 <= len(reports) == len(rows) <= steps
        or stop not in ("complete", "timeout", "failed")
        or (stop == "complete") != (len(rows) == steps)
    ):
        raise ValueError("Incomplete height series.")
    with localcontext() as ctx:
        ctx.prec = 60
        k = (18 - 8 * Decimal(2).sqrt()) / 7
        if data["k"] != str(k):
            raise ValueError("Incorrect limiting constant.")
        for i, (report, row) in enumerate(zip(reports, rows), 1):
            timer.check()
            if (
                report["schema"] != SCHEMA
                or report["mode"] != mode
                or report["order"] != [0, 1, 2]
                or report["input"] != [["0", "0"], ["1", "0"], [t, f"1e-{i}"]]
            ):
                raise ValueError("Incorrect input or mode for height series.")
            verify_export(report, seconds=max(0.01, timer.remaining()))
            if row != _row(report, k):
                raise ValueError("The height summary differs from the verified result.")
    quantity = str(steps) if stop == "complete" else f"partial, {len(rows)} of {steps}"
    return f"{EVIDENCE[mode]} ({quantity} heights)"


def experiment(t="limit", mode="fast", steps=5, seconds=300, progress=None, cancel=None):
    """Use the algebraic limiting abscissa in CAD, a rational proxy elsewhere."""
    runtime = Runtime(seconds, progress, cancel)
    if mode not in EVIDENCE or type(steps) is not int or not 2 <= steps <= 8:
        raise ValueError("Choose a numerical, interval or exact sweep of 2–8 heights.")
    with localcontext() as ctx:
        ctx.prec = 60
        k = (18 - 8 * Decimal(2).sqrt()) / 7
        if t == "limit":
            t = (
                LIMIT_X
                if mode == "exact"
                else str((1 - (1 + 2 * Decimal(2).sqrt()) / 7).quantize(Decimal("1e-30")))
            )
        t = str(t).strip()
        value = expression(t)
        if isinstance(value, list):
            if mode != "exact":
                raise ValueError("Use Exact CAD for an algebraic apex.")
        elif not 0 < value <= 0.5:
            raise ValueError("Use an apex in (0, 0.5].")
        elif 100 * value * (2 - value) < 1:
            raise ValueError("Choose t ≥ 0.005013 so the unit side remains longest at h = 0.1.")
        rows, reports = [], []
        stop, message = "complete", ""

        for i in range(1, steps + 1):
            h = f"1e-{i}"

            def update(height=h, step=i, **state):
                runtime.progress(height=height, step=step, total=steps, **state)

            try:
                runtime.check()
                update(stage="experiment")
                report = solve(
                    [["0", "0"], ["1", "0"], [t, h]],
                    mode=mode,
                    gap="1e-7",
                    budget=6000,
                    seconds=max(0.01, runtime.remaining()),
                    progress=update,
                    cancel=runtime.cancel,
                )
            except (TimeoutError, ComputationFailed, KernelUnavailable) as exc:
                if not rows:
                    raise
                stop = "timeout" if isinstance(exc, TimeoutError) else "failed"
                message = f"Stopped at h = {h}. {exc}"
                break
            if report["order"] != [0, 1, 2]:
                raise ValueError("Choose a normalized t that keeps the unit side longest.")
            if mode != "fast":
                reports.append(report)
            rows.append(_row(report, k))
        return {
            "schema": SWEEP_SCHEMA,
            "t": t,
            "steps": steps,
            "stop": stop,
            "message": message,
            "rows": rows,
            "reports": reports,
            "mode": mode,
            "k": str(k),
            "evidence": EVIDENCE[mode],
        }


def contact_maps(report, n=64):
    """A sampled preview, separate from CAD and never used in the proof.

    Classify rational cell centers by the actual support functions from the
    geometric solver. A CAD region may touch another along an equality set.
    Choose just one in that case. Store each row as runs rather than pixels.
    """
    from ..solver import Chart, matrix, triangle

    cover, cad = report["certificate"]["cover"], report["cad"]
    if cad["method"].startswith("Area cap"):
        return []
    tri = triangle(*cover["proxy"])
    maps = []
    for box in cover["regions"]:
        chart = Chart(*box["chart"])
        a, b, c, d = map(rational, box["bounds"])
        segments = []
        labels = {
            tuple(cell["contacts"]): i
            for i, cell in enumerate(cad["cells"], 1)
            if cell["chart"] == box["chart"]
        }
        for row in range(n):
            q = c + (d - c) * (2 * row + 1) / (2 * n)
            last = 0
            for col in range(n):
                s = a + (b - a) * (2 * col + 1) / (2 * n)
                current, contacts = matrix(tri, chart, s, q)
                idx = labels.get(contacts)
                if idx is None:
                    # The support routine can choose a different tied vertex.
                    idx = next(
                        (
                            i
                            for cs, i in labels.items()
                            if matrix(tri, chart, s, q, cs)[0] == current
                        ),
                        0,
                    )
                if idx != last:
                    if idx:
                        segments.append([idx, row, col, col])
                    last = idx
                if idx:
                    segments[-1][-1] = col + 1
        maps.append(
            {
                "chart": box["chart"],
                "size": n,
                "runs": segments,
                "bounds": list(map(float, (a, b, c, d))),
                "proxy": cover["epsilon"] != "0",
            }
        )
    return maps
