"""Independent geometric, arithmetic, and certificate tests of the application."""

import copy
import json
from fractions import Fraction
from itertools import permutations
from math import isclose, sqrt
from threading import Event

import numpy as np
import pytest
from shapely.geometry import Polygon
from sympy import Matrix, Rational, ones, zeros

from research.mo352563 import solver as m
from research.mo352563.packing import exact, explore
from research.mo352563.packing.bounds import outward, replay, rotation_bound, search
from research.mo352563.packing.engine import EXAMPLE, Cancelled, solve, verify_export
from research.mo352563.packing.explore import experiment, heatmap
from research.mo352563.packing.geometry import inspect
from research.mo352563.packing.inputs import expression, normalize, read_vertices
from research.mo352563.packing.numerical import CHARTS, FAMILIES, K, _values, scores

Q = m.Q
T = m.triangle(".42", ".67")


def check_physical(report):
    """Shapely and pairwise distances are independent numerical checks only."""
    g = report["geometry"]
    tri = Polygon(g["vertices"])
    p, q = map(Polygon, g["pieces"])
    slack = tri.area * 1e-9
    assert p.is_valid and q.is_valid
    for poly in (p, q):
        assert poly.symmetric_difference(poly.convex_hull).area < slack
        assert poly.difference(tri).area < slack
        assert abs(poly.area - g["pieceArea"]) < slack
    assert p.intersection(q).area < slack
    assert abs(p.area + q.area + g["wastedArea"] - tri.area) < slack
    assert isclose((p.area + q.area) / tri.area, g["coverage"], abs_tol=1e-9)
    a, b = map(np.asarray, g["pieces"])
    distances = lambda points: np.linalg.norm(points[:, None] - points, axis=-1)
    assert np.allclose(distances(a), distances(b), atol=1e-10, rtol=1e-10)
    start, end = np.asarray(g["line"])
    off = end - start

    def signed(points):
        delta = points - start
        return delta[:, 0] * off[1] - delta[:, 1] * off[0]

    side = 1 if np.mean(signed(a)) > 0 else -1
    assert min(side * signed(a)) > -slack
    assert max(side * signed(b)) < slack
    assert len(report["faceStates"]) == 7 and "maximum" in report["faceStates"]
    assert abs(sum(g["weights"]) - 1) < 1e-12 and min(g["weights"]) >= 0
    assert min(g["slack"]) >= 0
    assert len(g["G3"]) <= 6
    assert 0 < g["coverage"] <= 1


@pytest.mark.parametrize(
    "value",
    [
        "__import__('os')",
        "2**2",
        "nan",
        "1/0",
        "",
        "1e200",
        "root(9,1,1)",
        "{1,2}",
        "lambda x:x",
        "π",
        True,
        None,
    ],
)
def test_invalid_scalar(value):
    with pytest.raises(ValueError):
        expression(value)


def test_literal_numbers():
    assert expression("0.1 + 2/7") == Fraction(27, 70)
    assert expression("3.5e-12") == Fraction(35, 10**13)
    assert expression("-.3") == Fraction(-3, 10)
    assert expression("sqrt(3)/2")[0] == "div"
    assert expression("root(2,-3,0,4)")[0] == "root"
    assert read_vertices(EXAMPLE)[0][2] == (Q(21, 5), Q(67, 10))


@pytest.mark.parametrize("mode", ["fast", "interval", "exact"])
def test_invalid_triangle(mode):
    for tri in (
        [[0, 0], [1, 1], [2, 2]],
        [[1, 1], [1, 1], [0, 1]],
        [[0, 1]],
        [["nan", 0], [1, 0], [0, 1]],
    ):
        with pytest.raises(ValueError):
            solve(tri, mode=mode)
    with pytest.raises(ValueError):
        solve(mode=mode, budget=0)
    with pytest.raises(ValueError):
        solve(mode=mode, seconds=0)


def test_modes_are_distinct(monkeypatch):
    monkeypatch.setattr(exact, "kernel", lambda: None)
    with pytest.raises(exact.KernelUnavailable):
        solve(mode="exact")
    with pytest.raises(ValueError):
        solve(mode="interval", strategy="rotation")
    with pytest.raises(ValueError):
        solve([[0, 0], [1, 0], [0.5, "sqrt(3)/2"]], mode="fast")
    report = solve()
    assert "certificate" not in report and "exact" not in report
    assert report["evidence"] == "numerical"
    with pytest.raises(ValueError):
        verify_export(report)
    ev = Event()
    ev.set()
    with pytest.raises(Cancelled):
        solve(cancel=ev)


def test_normalization_and_original_frame():
    pts = tuple((3 - 2 * int(y), -5 + 2 * int(x)) for x, y in [(0, 0), (100, 0), (42, 67)])
    for perm in permutations(pts):
        frame = normalize(read_vertices(perm)[0])
        assert frame.tri == T
        assert tuple(frame.world(p) for p in frame.tri) == tuple(
            frame.vertices[i] for i in frame.order
        )
        report = solve(perm)
        check_physical(report)
        assert isclose(report["geometry"]["coverage"], 4 / (3 + sqrt(7853 / 6253)), abs_tol=1e-12)


def test_large_translation_preserves_unit_drawing():
    x = 10**25
    pts = [[x, 0], [x + 10, 0], [str(x) + "+4.2", "6.7"]]
    r = solve(pts, mode="interval")
    assert r["geometry"]["unit"] == solve(mode="interval")["geometry"]["unit"]
    assert r["exact"]["vertices"][1][0] == str(x + 10)
    assert r["geometry"]["vertices"][0] == r["geometry"]["vertices"][1]
    assert verify_export(r) == "certified-interval"
    with pytest.raises(ValueError, match="drawing range"):
        solve([[0, 0], ["1e-100*1e-100", 0], [0, "1e-100*1e-100"]])


def test_seven_systems_independently():
    # Compare the explicit FLINT formulas to exact bordered linear solves in SymPy.
    for chart in CHARTS:
        for s, q in ((Q(0), Q(-1)), (Q(1), Q(1)), (Q(2, 5), Q(0)), (Q(1, 3), Q(-1, 7))):
            d, _ = m.matrix(T, chart, s, q)
            found = list(m.face_systems(d))
            assert len(found) == 7
            for face, den, w in found:
                k = len(face)
                sub = Matrix([[Rational(str(d[i][j])) for j in face] for i in face])
                system = sub.row_join(-ones(k, 1)).col_join(ones(1, k).row_join(zeros(1, 1)))
                assert Rational(str(den)) == system.det()
                if not den:
                    assert w is None
                    continue
                answer = system.inv()[:, k]
                assert list(answer) == [Rational(str(w[j])) for j in face] + [
                    Rational(str(m.quad(d, w)))
                ]


def test_fast_grid_against_exact_all_charts():
    rng = np.random.default_rng(352563)
    s, q = rng.uniform(size=27), rng.uniform(-1, 1, 27)
    s[:3], q[:3] = (0, 1, 0.5), (-1, 1, 0)
    values = _values(0.42, 0.67, np.arange(12)[:, None], s, q)
    for j, chart in enumerate(CHARTS):
        for i, (a, b) in enumerate(zip(s, q)):
            w, _ = m.fixed(T, chart, m.rational(str(a)), m.rational(str(b)))
            assert np.isclose(values[j, i], float(w.coverage), atol=5e-13, rtol=1e-12)


def test_reference_segments_and_singular_ties():
    frame = normalize(read_vertices([[0, 0], [1, 0], ["1/2", "3/5"]])[0])
    for ch in CHARTS:
        for s in (Q(0), Q(1)):
            w = m.fixed(frame.tri, ch, s, Q(-1))[0]
            r = inspect(frame, w)
            assert len(r["geometry"]["V" if s else "U"]) == 2
            check_physical(r)
    w = m.fixed(frame.tri, m.Chart(0, 1, -1, -1), Q(1, 2), Q(0))[0]
    report = inspect(frame, w)
    assert report["exact"]["coverage"] == "1"
    assert "singular" in report["faceStates"] and report["faceStates"].count("maximum") > 1


def test_random_feasible_samples():
    for pts in np.random.default_rng(2026).integers(-20, 21, size=(40, 3, 2)):
        if not m.area2(pts.tolist()):
            continue
        r = solve(pts.tolist())
        check_physical(r)
        assert r["geometry"]["coverage"] >= max(r["strategies"].values()) - 1e-11


def test_bernstein_replay_and_tampering():
    r = solve(mode="interval", gap="1e-10")
    assert verify_export(json.loads(json.dumps(r))) == "certified-interval"
    cover = r["certificate"]["cover"]
    lo, hi = map(m.rational, (cover["lower"], cover["upper"]))
    assert (4 / lo - 3) ** 2 >= Q(7853, 6253) >= (4 / hi - 3) ** 2
    assert hi - lo <= Q(1, 10**10)
    assert r["outwardPercent"] == outward(lo, hi)
    assert (
        m.rational(r["outwardPercent"][0])
        <= 100 * lo
        <= 100 * hi
        <= m.rational(r["outwardPercent"][1])
    )
    for fn in (
        lambda x: x["certificate"]["cover"]["splits"].pop(),
        lambda x: x["certificate"]["cover"].update(upper="1/3"),
        lambda x: x["geometry"]["pieces"][0].pop(),
        lambda x: x["exact"].update(coverage="1"),
        lambda x: x["outwardPercent"].reverse(),
        lambda x: x.update(evidence="cas-exact"),
    ):
        fake = copy.deepcopy(r)
        fn(fake)
        with pytest.raises(ValueError):
            verify_export(fake)


def test_budget_timeout_and_cad_cover():
    r = solve(mode="interval", budget=24, gap="1e-12")
    assert not r["interval"]["met"] and r["interval"]["stop"] == "budget"
    verify_export(r)

    def timeout():
        raise TimeoutError

    w, cert = search(T, check=timeout)
    assert cert["stop"] == "timeout"
    assert replay(T, cert) == w
    with pytest.raises(TimeoutError):
        search(T, cad=True, check=timeout)
    w, cert = search(T, cad=True)
    assert replay(T, cert, cad=True) == w
    cert["regions"][0]["bounds"][0] = "0"
    with pytest.raises(ValueError):
        replay(T, cert, cad=True)


def test_strategy_heatmap_and_thin_limit():
    chart = heatmap(40, True)
    assert len(chart["index"]) == 1965
    assert np.all(np.array(chart["layers"]["gain"]) >= 0)
    assert max(chart["layers"]["gain"]) > 0.0001
    assert np.allclose(
        chart["layers"]["gain"], np.subtract(chart["layers"]["search"], chart["layers"]["best"])
    )
    for i in range(0, len(chart["index"]), 37):
        row, col = divmod(chart["index"][i], 40)
        t, h = (2 * col + 1) / 160, (2 * row + 1) / 160
        assert 0 < t <= 0.5 and h > 0 and (1 - t) ** 2 + h * h <= 1
        expected = scores(t, h)
        assert all(abs(chart["layers"][key][i] - x) < 1e-13 for key, x in zip(FAMILIES, expected))
        assert K < chart["layers"]["best"][i] <= chart["layers"]["search"][i] + 1e-14 <= 1 + 1e-12
    for strategy in FAMILIES:
        r = solve(strategy=strategy)
        check_physical(r)
        assert r["geometry"]["coverage"] == pytest.approx(r["strategies"][strategy], abs=1e-12)
    sweep = experiment(mode="interval", steps=3)
    assert verify_export(json.loads(json.dumps(sweep))) == "certified-interval (3 heights)"
    rows = sweep["rows"]
    assert all(row["met"] and row["upperGap"] > 0 for row in rows)
    assert rows[2]["upperGap"] < rows[1]["gap"] < rows[0]["gap"]
    assert rows[-1]["coverage"] == pytest.approx(K, abs=1e-7)
    sweep["rows"][1]["bracket"][0] = "100"
    with pytest.raises(ValueError, match="summary"):
        verify_export(sweep)
    with pytest.raises(ValueError, match="interval sweep"):
        verify_export(experiment(steps=2))


def test_tilted_reflection_is_not_a_named_strategy():
    r = solve([[0, 0], [1, 0], [".454", ".04"]])
    assert r["geometry"]["coverage"] > max(r["strategies"].values()) + 1e-6
    check_physical(r)


def test_partial_sweep_only_keeps_finished_certificates(monkeypatch):
    def stop_on_second(pts, **kwargs):
        if pts[2][1] == "1e-2":
            raise TimeoutError("Test time limit")
        return solve(pts, **kwargs)

    monkeypatch.setattr(explore, "solve", stop_on_second)
    partial = experiment(t="1/3", mode="interval", steps=3)
    assert partial["stop"] == "timeout"
    assert len(partial["rows"]) == len(partial["reports"]) == 1
    assert "1e-2" in partial["message"]
    assert "partial, 1 of 3" in verify_export(partial)
    partial["stop"] = "complete"
    with pytest.raises(ValueError, match="Incomplete"):
        verify_export(partial)


def test_rotation_switch_bound():
    # Sample both sides of a support switch and boxes containing the switch.
    rng = np.random.default_rng(352563)
    ch = m.Chart(0, 1, -1, 1)
    for t, h in [("3/10", "2/5"), (".45308183932", "1e-6"), ("1/2", "2/3")]:
        tri = m.triangle(t, h)
        h = tri[2][1]
        for _ in range(80):
            a, b = sorted(Q(int(x), 100) for x in rng.integers(0, 101, 2))
            c, d = sorted(
                max(Q(-1), min(Q(1), h * Q(int(x), 50))) for x in rng.integers(-20, 100, 2)
            )
            bound = rotation_bound(tri, (ch, a, b, c, d), Q(1))
            for s, q in [(a, c), (a, d), (b, d), (b, c), ((a + b) / 2, (c + d) / 2)]:
                assert m.fixed(tri, ch, s, q)[0].coverage <= bound
    w, cert = search(tri, cad=True)
    assert replay(tri, cert, cad=True) == w


def test_focused_heatmap_resamples_at_rational_centers():
    zoom = heatmap(40, True, True)
    assert zoom["focus"] is True
    assert zoom["denominator"] == 5 * heatmap(40)["denominator"]
    assert zoom["index"] == list(range(40 * 70))
    for idx in [0, 123, 987, 2799]:
        j, i = divmod(idx, 40)
        t = Q(zoom["left"] + 2 * i + 1, zoom["denominator"])
        h = Q(2 * j + 1, zoom["denominator"])
        assert Q(2, 5) < t < Q(1, 2) and 0 < h < Q(7, 40)
        assert zoom["layers"]["best"][idx] == pytest.approx(max(scores(float(t), float(h))))
    assert max(zoom["layers"]["gain"]) > 0.0005
