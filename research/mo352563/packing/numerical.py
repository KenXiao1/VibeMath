"""Deterministic chart search and the human-readable constructions of §2.

Floating point chooses directions only. The final witness is rebuilt using
rational numbers, which makes no claim about the global numerical optimum.
"""

from itertools import combinations
from math import hypot, isfinite, sqrt

import numpy as np

from ..solver import Chart, Q, charts, fixed, rational

CHARTS = tuple(charts())
K = (18 - 8 * sqrt(2)) / 7
T0 = 1 - (1 + 2 * sqrt(2)) / 7
FAMILIES = ("reflection", "apexGlide", "baseGlide", "rotation")


def scores(t, h):
    """Four feasible lower constructions in normalized shape space, also vectorized."""
    a, b = np.hypot(t, h), np.hypot(1 - t, h)
    z = np.sqrt(2 * b * (1 - t + b)) / (1 + b) ** 2
    return np.array(
        [2 / (3 - 2 * t), 4 * a / (3 * a + b), 4 * b / (3 * b + 1), 4 * z / (1 + 2 * z)]
    )


def seeds(tri):
    """Invert the rational charts for side reflections and bisector directions."""
    points = [tuple(map(float, p)) for p in tri]
    for i, j in combinations(range(3), 2):
        k = 3 - i - j

        def ray(a, b):
            x, y = points[a][0] - points[b][0], points[a][1] - points[b][1]
            length = hypot(x, y)
            return x / length, y / length, length

        x, y, a = ray(i, k)
        u, v, b = ray(j, k)
        dx, dy, l = ray(j, i)
        s = a / (a + b)
        norm = hypot(x + u, y + v)
        proj = -a * (x * dx + y * dy) / l
        choices = [(s, x * u - y * v, x * v + y * u, -1, "glide")]
        if norm:
            choices.append((s, norm / 2, (y * u - x * v) / norm, 1, "rotation"))
        if 0 <= proj <= 1:
            choices.append((proj, 1 - 2 * dx * dx, -2 * dx * dy, -1, "reflection"))
        for split, cos, sin, det, name in choices:
            sign = 1 if cos >= 0 else -1
            q = sin / (sign + cos)
            if isfinite(q) and abs(q) <= 1 + 1e-12:
                yield Chart(i, j, sign, det), split, min(1.0, max(-1.0, q)), name


def _values(t, h, ids, s, q):
    """Broadcast the support maxima and seven stationary systems over sample arrays."""
    i, j, sign, det = np.moveaxis(np.array(CHARTS)[ids], -1, 0)
    c, sn = sign * (1 - q * q) / (1 + q * q), sign * 2 * q / (1 + q * q)
    tri = [(0.0, 0.0), (1.0, 0.0), (t, h)]

    def coord(a):
        return np.where(a == 2, t, a), np.where(a == 2, h, 0.0)

    z = tuple((1 - s) * x + s * y for x, y in zip(coord(i), coord(j)))

    def replace(which):
        return [
            tuple(np.where(which == idx, x, y) for x, y in zip(z, pt)) for idx, pt in enumerate(tri)
        ]

    def rotate(poly):
        return [(c * x - det * sn * y, sn * x + det * c * y) for x, y in poly]

    def normals(poly):
        return [(y1 - y0, x0 - x1) for (x0, y0), (x1, y1) in zip(poly, poly[1:] + poly[:1])]

    def mixed(ns, poly):
        return sum(
            np.maximum(
                np.maximum(x * poly[0][0] + y * poly[0][1], x * poly[1][0] + y * poly[1][1]),
                x * poly[2][0] + y * poly[2][1],
            )
            for x, y in ns
        )

    u, rv, nt = replace(j), rotate(replace(i)), normals(tri)
    b = mixed(nt, rotate(tri))
    d = h + mixed(nt, rv)
    f = h + mixed(rotate(nt), u)
    g = h + 2 * mixed(normals(u), rv)
    best = np.maximum(h, g)
    with np.errstate(divide="ignore", invalid="ignore", over="ignore"):
        for off, diag in ((b, h), (d, g), (f, g)):
            x = (diag - off) / (h - 2 * off + diag)
            value = x * x * h + 2 * x * (1 - x) * off + (1 - x) ** 2 * diag
            best = np.maximum(best, np.where((0 <= x) & (x <= 1), value, 0))
        a, m, n = h - 2 * d + g, b - d - f + g, h - 2 * f + g
        determinant = a * n - m * m
        x = ((g - d) * n - (g - f) * m) / determinant
        y = ((g - f) * a - (g - d) * m) / determinant
        z = 1 - x - y
        value = h * (x * x + y * y) + g * z * z + 2 * (b * x * y + d * x * z + f * y * z)
        best = np.maximum(best, np.where((x >= 0) & (y >= 0) & (z >= 0), value, 0))
    return 2 * h / best


def _exact_seed(tri, ch, s, q):
    # Take decimal directions as rational samples. Preserve a vertical cut exactly.
    split = (
        tri[2][0]
        if ch[:2] == (0, 1) and q == 0 and s == float(tri[2][0])
        else rational(str(float(s)))
    )
    return fixed(tri, ch, split, rational(str(float(q))))[0]


def tilted(t, h, rounds=12):
    """Follow the reflection contact s=t+h*q, where a box search can be slow."""
    t, h = np.atleast_1d(t, h)
    t, h = t[:, None], h[:, None]
    ids = np.zeros((1, 1), dtype=int)
    width = np.minimum(0.5, h)
    center = np.zeros_like(h)
    for _ in range(rounds):
        q = np.clip(center + width * np.linspace(-1, 1, 9), -1, 1)
        s = t + h * q
        val = np.where((s >= 0) & (s <= 1), _values(t, h, ids, s, q), -1)
        idx = np.argmax(val, axis=1)[:, None]
        center = np.take_along_axis(q, idx, axis=1)
        width = width / 4
    return center[:, 0], np.max(val, axis=1)


def initial(tri):
    t, h = map(float, tri[2])
    if h <= 0 or not isfinite(h) or t <= 0:
        raise ValueError("Apex is outside floating-point range. Use rational interval mode.")
    yield fixed(tri, Chart(0, 1, -1, -1), tri[2][0], Q(0))[0]
    if h < 0.25 and t > 0.25:
        q = rational(str(float(tilted(t, h)[0][0])))
        s = tri[2][0] + tri[2][1] * q
        if 0 <= s <= 1:
            yield fixed(tri, Chart(0, 1, -1, -1), s, q)[0]
    for ch, s, q, _ in seeds(tri):
        yield _exact_seed(tri, ch, s, q)


def numerical(tri, *, preview=False, strategy=None, check=lambda: None):
    """Search all 12 charts. Use nearby explicit packings as additional starts."""
    t, h = map(float, tri[2])
    if h < 1e-14:
        raise ValueError("For heights below 1e−14 of the longest side use interval or exact mode.")
    if strategy:
        target = {
            "reflection": (2, "reflection"),
            "apexGlide": (2, "glide"),
            "baseGlide": (1, "glide"),
            "rotation": (1, "rotation"),
        }.get(strategy)
        for ch, s, q, label in seeds(tri):
            if target == (3 - ch.i - ch.j, label):
                return _exact_seed(tri, ch, s, q), 1
        raise ValueError("Unknown construction.")

    candidates = list(initial(tri))
    if preview:
        return max(candidates, key=lambda w: w.coverage), len(candidates)
    ids = np.arange(12)[:, None]
    # Cover q=0 and the narrow band |q| = O(h) important in the flat limit.
    qs = np.unique(np.r_[np.linspace(-1, 1, 23), np.linspace(-1, 1, 13) * min(1.0, 3 * h)])
    ss, qq = np.meshgrid(np.linspace(0, 1, 13), qs)
    s, q = np.broadcast_arrays(np.tile(ss.ravel(), (12, 1)), qq.ravel())
    vals = _values(t, h, ids, s, q)
    count = vals.size + len(candidates)
    # Refine the best grid point of each chart, plus each construction.
    idx = np.argmax(vals, axis=1)
    sx, qx = s[ids[:, 0], idx], q[ids[:, 0], idx]
    starts = [(i, sx[i], qx[i]) for i in range(12)]
    starts += [(CHARTS.index(w.chart), float(w.s), float(w.q)) for w in candidates]
    ids, s, q = (np.array(x)[:, None] for x in zip(*starts))
    ds, dq = np.meshgrid([-1, 0, 1], [-1, 0, 1])
    ds, dq = ds.ravel(), dq.ravel()
    n = np.arange(len(starts))
    for level in range(29):
        check()
        step = 2.0 ** (-level - 4)
        x = np.clip(s + step * ds, 0, 1)
        y = np.clip(q + step * min(1.0, 4 * h) * dq, -1, 1)
        vals = _values(t, h, ids, x, y)
        count += vals.size
        best = np.argmax(vals, axis=1)
        s, q = x[n, best, None], y[n, best, None]
    for a, b, c in zip(ids[:, 0], s[:, 0], q[:, 0]):
        candidates.append(_exact_seed(tri, CHARTS[a], b, c))
    return max(candidates, key=lambda w: w.coverage), count
