"""Recover and check a packing. Only the final view is rounded for drawing."""

import math

from ..solver import (
    Q,
    add,
    area2,
    dot,
    dot3,
    face_systems,
    hull,
    matrix,
    minkowski,
    mul,
    parts,
    quad,
    simplex_max,
    sub,
    verify,
)


def projection(value, convert=float):
    if isinstance(value, (tuple, list)):
        return [projection(x, convert) for x in value]
    if isinstance(value, dict):
        return {k: projection(x, convert) for k, x in value.items()}
    if value is None:
        return None
    n = convert(value)
    if convert is float and not math.isfinite(n):
        raise ValueError("These coordinates exceed the drawing range. Rescale the triangle.")
    return n


def separator(tri, chart, s, p, q):
    """f(x)=n·x+c. The support gap, not the reference edge, sets the level."""
    i, j = chart.i, chart.j
    k = 3 - i - j
    z = add(mul(1 - s, tri[i]), mul(s, tri[j]))
    e = sub(z, tri[k])
    n = e[1], -e[0]
    n = mul(1 / dot(n, sub(tri[j], tri[i])), n)
    c = -dot(n, tri[i])
    lo = max(dot(n, x) for x in p) + c
    hi = min(dot(n, x) for x in q) + c
    level = (lo + hi) / 2
    if not (0 < lo <= hi < 1 and dot(n, tri[k]) + c == s):
        raise ArithmeticError("Invalid separating line.")
    base = add(mul(1 - level, tri[i]), mul(level, tri[j]))
    if level <= s:
        other = add(mul(1 - level / s, tri[i]), mul(level / s, tri[k]))
    else:
        r = (level - s) / (1 - s)
        other = add(mul(1 - r, tri[k]), mul(r, tri[j]))
    return z, n, c, level, (base, other)


def inspect(frame, witness):
    tri = frame.tri
    p, q = verify(tri, witness)
    chart, s, r, weights = witness.chart, witness.s, witness.q, witness.weights
    u, v, rot, _, _ = parts(tri, chart, s, r)
    rt, rv = tuple(map(rot, tri)), tuple(map(rot, v))
    g3 = minkowski(u, rv)
    wsum = ((Q(0), Q(0)),)
    for w, poly in zip(weights, (tri, rt, g3)):
        wsum = minkowski(wsum, tuple(mul(w, x) for x in poly))
    m, contacts = matrix(tri, chart, s, r)
    value, _ = simplex_max(m)
    slack = [value - dot3(row, weights) for row in m]
    if min(slack) < 0 or quad(m, weights) != value or area2(wsum) != value:
        raise ArithmeticError("The first variation or sum area failed verification.")
    states, faces = [], []
    for _, det, w in face_systems(m):
        score = quad(m, w) if w is not None else None
        state = (
            "singular"
            if w is None
            else "outside"
            if min(w) < 0
            else "maximum"
            if score == value
            else "retained"
        )
        states.append(state)
        faces.append({"determinant": det, "weights": w, "value": score})

    z, n, c, level, endpoints = separator(tri, chart, s, p, q)
    coverage = witness.coverage
    area = area2(tri) * frame.scale2 / 2
    R = tuple(zip(rot((Q(1), Q(0))), rot((Q(0), Q(1)))))
    data = {
        "vertices": frame.vertices,
        "triangle": tri,
        "s": s,
        "q": r,
        "z": z,
        "U": hull(u),
        "V": hull(v),
        "RT": hull(rt),
        "RV": hull(rv),
        "G3": g3,
        "W": wsum,
        "R": R,
        "D": m,
        "weights": weights,
        "value": value,
        "slack": slack,
        "faces": faces,
        "normal": n,
        "offset": c,
        "level": level,
        "line": list(map(frame.world, endpoints)),
        "pieces": [list(map(frame.world, points)) for points in (p, q)],
        "coverage": coverage,
        "wasteFraction": 1 - coverage,
        "area": area,
        "pieceArea": area * coverage / 2,
        "wastedArea": area * (1 - coverage),
    }
    return {
        # Keep a unit-scale drawing independent of loss of precision in the
        # original coordinates (e.g. a short side translated very far away).
        "geometry": projection({**data, "unit": {"pieces": (p, q), "line": endpoints}}),
        "exact": projection(data, str),
        "order": list(frame.order),
        "chart": list(chart),
        "contacts": list(contacts),
        "faceStates": states,
    }
