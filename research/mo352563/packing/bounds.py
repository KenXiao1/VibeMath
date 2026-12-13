"""Rational Bernstein enclosures, full-cover transcripts and exact CAD pruning."""

import heapq
import re
from collections import defaultdict
from itertools import count
from math import isqrt

from ..solver import Chart, Q, charts, enclosure, fixed, rational, verify


def roots():
    return [(ch, Q(0), Q(1), Q(q), Q(q + 1)) for ch in charts() for q in (-1, 0)]


def outward(low, high, places=12):
    """Percentages rounded outwards using exact integer arithmetic."""
    scale = 100 * 10**places

    def fmt(n):
        a, b = divmod(int(n), 10**places)
        return f"{a}.{b:0{places}d}"

    return [fmt((rational(low) * scale).floor()), fmt((rational(high) * scale).ceil())]


def children(box, axis):
    ch, a, b, c, d = box
    if axis == "s":
        x = (a + b) / 2
        return (ch, a, x, c, d), (ch, x, b, c, d)
    if axis == "q":
        x = (c + d) / 2
        return (ch, a, b, c, x), (ch, a, b, x, d)
    raise ValueError("Invalid subdivision axis.")


def _axis(box, split_q, height):
    _, a, b, c, d = box
    if (d - c) ** 2 > 256 * (b - a):
        return "q"
    # Near a flat limit the useful angular width is proportional to h.
    # Keep a positive fairness constant for each fixed h without spending
    # the entire budget bisecting s before q is anywhere near that scale.
    if (b - a) ** 2 * min(1, 64 * height) > 256 * (d - c):
        return "s"
    return "q" if split_q else "s"


def rotation_bound(tri, box, upper):
    """Extra G3-only bound for the negative-cosine rotation over the base.

    A support switch here can cross hundreds of otherwise similar leaves.
    Keep the max for that contact and use two fixed vertices for the others.
    Each resulting A cos(theta) + B sin(theta) has A >= 0, hence no strict
    minimum inside [-pi/2,pi/2]. See the derivation in mathematics.md.
    """
    ch, a, _, start, end = box
    if ch != (0, 1, -1, 1) or tri[:2] != ((0, 0), (1, 0)):
        return upper
    t, h = tri[2]

    def endpoint(q):
        c, sn = 1 - q * q, 2 * q
        return (h * c + (h * h - t * (1 - t)) * sn + a * max(0, (1 - t) * sn - h * c)) / (1 + q * q)

    # At the switch the support sum is h*b. Rounding b down only weakens
    # the bound. Including that value even outside the box is also safe.
    scale = 10**60
    b = Q(isqrt(int((((1 - t) ** 2 + h * h) * scale**2).floor())), scale)
    lower = h + 2 * min(endpoint(start), endpoint(end), h * b)
    return min(upper, 2 * h / lower) if lower > 0 else upper


def _trial(tri):
    """Seed the rational search near §2's directions using only integers and Q.

    Rounding down to the grid chooses legal trial directions. It is *not*
    a bound on a construction's coverage. Recompute every score from scratch.
    """
    t, h = tri[2]
    scale = 10**16

    def sqrt_floor(x):
        return Q(isqrt(int((x * scale**2).floor())), scale)

    def grid(x):
        return Q(int((x * scale).floor()), scale)

    apex = Chart(0, 1, -1, -1)
    candidates = [fixed(tri, apex, t, Q(0))[0]]
    if (1 - t) ** 2 + h**2 == 1:
        candidates.append(fixed(tri, Chart(0, 2, 1, -1), Q(1, 2), -h / (2 - t))[0])
    a = sqrt_floor(t * t + h * h)
    b = sqrt_floor((1 - t) ** 2 + h * h)
    if a and b:
        bisector = grid(a / (a + b))
        ratio = grid(1 / (1 + b))
        d = sqrt_floor(2 + 2 * (1 - t) / b)
        for ch, s, q in (
            (apex, bisector, h * (1 - 2 * t) / (a * b + t * (1 - t) + h * h)),
            (Chart(0, 2, 1, -1), ratio, -h / (b + 1 - t)),
            (Chart(0, 2, 1, 1), ratio, 2 * h / (b * d * (2 + d))),
        ):
            if 0 <= s <= 1 and -1 <= q <= 1:
                candidates.append(fixed(tri, ch, s, grid(q))[0])
    # Tilted reflections can beat all four explicit packings. Sampling along
    # the contact s=t+h*q is only a warm start, with no unimodality hypothesis.
    if h < Q(1, 4) and t > Q(1, 4):
        center, radius = Q(0), h
        for _ in range(9):
            nearby = []
            for j in range(-4, 5):
                q = center + radius * j / 4
                s = t + h * q
                if 0 <= s <= 1 and -1 <= q <= 1:
                    nearby.append(fixed(tri, apex, s, q)[0])
            best = max(nearby, key=lambda w: w.coverage)
            candidates.append(best)
            center, radius = best.q, radius / 4
    return max(candidates, key=lambda w: w.coverage)


def _record(best, upper, tree):
    return {
        "tree": "".join(tree),
        "boxes": len(tree),
        "lower": str(best.coverage),
        "upper": str(upper),
        "sample": {"chart": list(best.chart), "s": str(best.s), "q": str(best.q)},
    }


def _combine(regions):
    """Enlarge surviving boxes to one closed rectangle per chart, never shrink."""
    grouped = defaultdict(list)
    for ch, *box in regions:
        grouped[ch].append(box)
    result = []
    for ch in sorted(grouped):
        a, b, c, d = zip(*grouped[ch])
        result.append(
            {
                "chart": list(ch),
                "bounds": list(map(str, [min(a), max(b), min(c), max(d)])),
                "leaves": len(a),
            }
        )
    return result


DEFAULT_GAP = Q(1, 1000000)


def search(
    tri,
    *,
    gap=DEFAULT_GAP,
    budget=5000,
    cad=False,
    epsilon=0,
    check=lambda: None,
    progress=lambda **kwargs: None,
):
    """Visit complete binary subdivisions. The two children are inserted atomically.

    For CAD, the rational proxy may differ from the true normalized apex by
    epsilon in L1. A matrix entry, and therefore the maximum, moves by at most
    25*epsilon. Keep equality as well as every potentially improving leaf.
    """
    if budget < 24 or gap <= 0 or epsilon < 0 or epsilon > Q(1, 4):
        raise ValueError("Invalid enclosure settings.")
    h = tri[2][1]
    best = _trial(tri)
    queue, tree, small, splits = [], [], [], []
    counter = count()
    cutoff_s, cutoff_q = Q(1, 512), min(Q(1, 512), h / 128)

    def may_win(upper):
        if cad:
            return 2 * h / upper <= 2 * h / best.coverage + 50 * epsilon
        return upper > best.coverage

    def add(box):
        nonlocal best
        witness, upper, split_q = enclosure(tri, box, choose_axis=True)
        upper = rotation_bound(tri, box, upper)
        if upper < witness.coverage:
            raise ArithmeticError("The rotation bound excludes its own witness.")
        idx = next(counter)
        tree.append(".")
        if witness.coverage > best.coverage:
            best = witness
        if may_win(upper):
            _, a, b, c, d = box
            # Resolve competing directions at small h and near symmetry,
            # where support changes crowd together. Do not chase a gap
            # below the proxy error. This heuristic cannot exclude a box.
            if (
                cad
                and b - a <= cutoff_s
                and d - c <= cutoff_q
                and upper - best.coverage
                <= max(50 * epsilon / h, min(h * h / 3000, (1 - best.coverage) / 100))
            ):
                small.append((upper, box))
                return
            if cad and ((b - a <= cutoff_s) != (d - c <= cutoff_q)):
                split_q = b - a <= cutoff_s
            heapq.heappush(queue, (-upper, idx, box, _axis(box, split_q, h)))

    for box in roots():
        add(box)
    reason = "complete"
    while queue and may_win(-queue[0][0]):
        if cad and best.coverage == 1 and not epsilon:
            break  # Equality with the area cap, checked again by the kernel.
        if not cad and -queue[0][0] <= best.coverage + gap:
            break
        if len(tree) + 2 > budget:
            reason = "budget"
            break
        try:
            check()
        except TimeoutError:
            if cad:
                raise
            reason = "timeout"
            break
        if len(tree) % 64 == 0:
            progress(
                stage="pruning" if cad else "bounding",
                boxes=len(tree),
                lower=float(best.coverage),
                upper=float(-queue[0][0]),
            )
        _, idx, box, axis = heapq.heappop(queue)
        tree[idx] = axis
        splits.append(idx)
        for child in children(box, axis):
            add(child)

    leaves = small + [(-neg, box) for neg, _, box, _ in queue]
    upper = max([best.coverage] + [u for u, _ in leaves])
    verify(tri, best)
    transcript = _record(best, upper, tree)
    transcript["splits"] = splits
    if cad:
        transcript.update(
            proxy=list(map(str, tri[2])),
            epsilon=str(epsilon),
            regions=_combine(box for u, box in leaves if may_win(u)),
        )
        if not transcript["regions"]:
            raise ArithmeticError("The complete cover did not preserve an optimizer.")
    else:
        transcript.update(
            tolerance=str(gap),
            stop=reason,
            budget=budget,
            met=upper - best.coverage <= gap,
            gap=str(upper - best.coverage),
        )
    return best, transcript


def _read_fraction(x):
    if not isinstance(x, str) or len(x) > 8192 or not re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", x):
        raise ValueError("Invalid certificate fraction.")
    return rational(x)


def replay(tri, record, *, cad=False, check=lambda: None):
    """Reconstruct each terminal rectangle and its proof without trusting the search."""
    tree = record["tree"]
    if not isinstance(tree, str) or not 24 <= len(tree) == record["boxes"] <= 200000:
        raise ValueError("Incorrect transcript size.")
    sample = record["sample"]
    ch = Chart(*sample["chart"])
    s, q = _read_fraction(sample["s"]), _read_fraction(sample["q"])
    if (
        any(type(x) is not int for x in ch)
        or ch not in tuple(charts())
        or not (0 <= s <= 1 and -1 <= q <= 1)
    ):
        raise ValueError("Invalid witness parameters.")
    w = fixed(tri, ch, s, q)[0]
    verify(tri, w)
    if str(w.coverage) != record["lower"]:
        raise ValueError("Lower witness does not match.")
    # tree is in allocation order, not DFS order. A splitter records its
    # children's indices in the separate split log.
    allocated = roots()
    expanded = set()
    for idx in record["splits"]:
        if type(idx) is not int or not 0 <= idx < len(allocated) or idx in expanded:
            raise ValueError("Invalid split sequence.")
        expanded.add(idx)
        allocated.extend(children(allocated[idx], tree[idx]))
        if len(allocated) > len(tree):
            raise ValueError("Truncated tree.")
    if len(allocated) != len(tree):
        raise ValueError("Incomplete cover.")
    upper, survivors = w.coverage, []
    epsilon = _read_fraction(record["epsilon"]) if cad else Q(0)
    h = tri[2][1]
    for idx, box in enumerate(allocated):
        if idx % 64 == 0:
            check()
        if idx in expanded:
            continue
        if tree[idx] != ".":
            raise ValueError("Missing split.")
        _, u = enclosure(tri, box)
        u = rotation_bound(tri, box, u)
        upper = max(upper, u)
        if cad and 2 * h / u <= 2 * h / w.coverage + 50 * epsilon:
            survivors.append(box)
    if str(upper) != record["upper"]:
        raise ValueError("Upper bound does not match the leaf enclosures.")
    if cad:
        if record["regions"] != _combine(survivors) or not survivors:
            raise ValueError("CAD regions do not cover all potential minimizers.")
    else:
        gap = upper - w.coverage
        tolerance = _read_fraction(record["tolerance"])
        if (
            not 0 < tolerance <= 1
            or str(gap) != record["gap"]
            or record["met"] is not (gap <= tolerance)
        ):
            raise ValueError("Incorrect interval width.")
        if (
            record["stop"] not in ("complete", "timeout", "budget")
            or (record["stop"] == "complete") != record["met"]
            or not len(tree) <= record["budget"] <= 200000
            or (record["stop"] == "budget" and len(tree) + 2 <= record["budget"])
        ):
            raise ValueError("Invalid stopping condition.")
    return w
