"""Live Mathematica integration tests. No canned solver answers are loaded."""

import json
import os
import subprocess
from pathlib import Path

import pytest
import sympy as sp

from research.mo352563.packing.engine import EXAMPLE, solve, verify_export
from research.mo352563.packing.exact import ComputationFailed, kernel
from research.mo352563.packing.explore import LIMIT_X, contact_maps, experiment

from .test_engine import check_physical

pytestmark = pytest.mark.skipif(
    kernel() is None or os.getenv("VIBEMATH_SKIP_KERNEL") == "1",
    reason="Local Wolfram kernel unavailable or explicitly disabled",
)


def isolate(report, name):
    x = sp.Symbol("x")
    root = report["roots"][name]
    poly = sp.Poly.from_list([sp.Integer(n) for n in reversed(root["coefficients"])], x)
    lo, hi = map(sp.Rational, root["isolation"])
    if lo == hi:
        assert poly.eval(lo) == 0 and poly.degree() == 1
    else:
        assert poly.count_roots(lo, hi) == 1 and hi - lo <= sp.Rational(1, 2**48)
    assert float(lo) - 1e-14 <= report["geometry"][name] <= float(hi) + 1e-14
    return poly


def test_wolfram_identities():
    script = Path(__file__).with_name("identities.wls")
    result = subprocess.run(
        [*kernel(), str(script)], text=True, timeout=90, capture_output=True, check=False
    )
    assert result.returncode == 0 and "all identities passed" in result.stdout, (
        result.stdout + result.stderr
    )


def test_example_and_literal_epigraph():
    r = solve(EXAMPLE, mode="exact")
    check_physical(r)
    assert r["evidence"] == "cas-exact" and len(r["cad"]["winningCells"]) >= 2
    assert len(r["geometry"]["pieces"][0]) == 5
    assert r["strategySigns"] == {"reflection": 1, "apexGlide": 0, "baseGlide": 1, "rotation": 1}
    # Eliminate the positive square root in 4/(3+sqrt(7853/6253)).
    p = isolate(r, "coverage")
    x = p.gens[0]
    assert sp.rem(6253 * (4 - 3 * x) ** 2 - 7853 * x**2, p.as_expr(), x) == 0
    assert r["geometry"]["coverage"] < 1
    for key in ("s", "q", "value"):
        isolate(r, key)
    assert verify_export(json.loads(json.dumps(r))) == "cas-exact"
    literal = solve(EXAMPLE, mode="exact", all_faces=True)
    assert literal["roots"] == r["roots"]
    assert all(not c["dominantFace"] for c in literal["cad"]["cells"])
    assert contact_maps(r, n=16)[0]["runs"]
    r["certificate"]["cover"]["regions"].clear()
    with pytest.raises(ValueError):
        verify_export(r)


@pytest.mark.parametrize(
    "t,h,degree",
    [
        ("2/5", "3/10", 4),
        ("0.454", "0.04", 5),
        ("1/3", "sqrt(2)/4", 4),
        (".45308183932", ".02", 4),
    ],
)
def test_algebraic_winners(t, h, degree):
    tri = [[0, 0], [1, 0], [t, h]]
    report = solve(tri, mode="exact", seconds=100)
    check_physical(report)
    assert isolate(report, "coverage").degree() == degree
    if "sqrt" in h:
        assert report["certificate"]["cover"]["epsilon"] != "0"
        assert "Sqrt" in report["exact"]["vertices"][2][1]
    else:
        interval = solve(tri, mode="interval", gap="1e-7")["interval"]
        assert (
            interval["lower"] - 1e-14 <= report["geometry"]["coverage"] <= interval["upper"] + 1e-14
        )
    if degree == 5:
        assert set(report["strategySigns"].values()) == {1}
        # A rational number strictly between the winning root and each
        # of the four explicit scores. All comparisons here are exact.
        x, y = sp.Rational(t), sp.Rational(h)
        a2, b2 = x * x + y * y, (1 - x) ** 2 + y * y
        b = sp.sqrt(b2)
        r = sp.Rational(956025, 10**6)
        assert sp.Rational(report["roots"]["coverage"]["isolation"][0]) > r
        assert r * (3 - 2 * x) > 2
        assert (4 - 3 * r) ** 2 * a2 < r**2 * b2
        assert (4 - 3 * r) ** 2 * b2 < r**2
        assert (r**2 * (1 + b) ** 4 - (4 - 2 * r) ** 2 * 2 * b * (1 - x + b)).expand().is_positive


def test_chart_seam_and_axis_reversal():
    r = solve([[2, 5], [2, -3], [-4, 5]], mode="exact")
    check_physical(r)
    assert r["exact"]["coverage"] == "48/49"
    assert {tuple(c["chart"]) for c in r["cad"]["cells"]} == {(0, 1, -1, 1), (0, 1, 1, 1)}
    assert abs(r["geometry"]["q"]) == 1


@pytest.mark.parametrize(
    "t,h", [(".4999999", ".6"), ("3/10", "5/7"), (".118", ".472"), (".45308183932", "1e-6")]
)
def test_near_symmetry_and_flat_limit(t, h):
    # Wide support cells in these examples used to exhaust the CAD budget.
    tri = [[0, 0], [1, 0], [t, h]]
    r = solve(tri, mode="exact", seconds=100)
    assert r["exact"]["coverage"] != "1"
    isolate(r, "coverage")
    cover = solve(tri, mode="interval", gap="1e-9")["certificate"]["cover"]
    lo, hi = map(sp.Rational, r["roots"]["coverage"]["isolation"])
    assert sp.Rational(cover["lower"]) <= hi and lo <= sp.Rational(cover["upper"])
    check_physical(r)


@pytest.mark.parametrize("t,h", [("1/2", "root(2,-3,0,4)"), ("1/5", "3/5")])
def test_symmetric_cad_with_singular_faces(t, h):
    report = solve([[0, 0], [1, 0], [t, h]], mode="exact")
    assert report["exact"]["coverage"] == "1" and report["exact"]["wastedArea"] == "0"
    assert "singular" in report["faceStates"]
    assert report["cad"]["method"] == "Area cap and equality CAD"
    check_physical(report)


def test_kernel_failures_are_explicit():
    with pytest.raises(ComputationFailed, match="nonnegative"):
        solve([[0, 0], [1, 0], [".5", "sqrt(-1)"]], mode="exact")
    with pytest.raises(TimeoutError):
        solve(mode="exact", seconds=0.1)


def test_real_roots_are_distinct():
    # (x-1)^2 (x-2) has two distinct roots, even if Solve repeats 1.
    points = [[0, 0], [1, 0], ["1/2", "root(2,-2,5,-4,1)"]]
    assert solve(points, mode="exact")["exact"]["vertices"][2][1] == "2"
    points[2][1] = "root(3,-2,5,-4,1)"
    with pytest.raises(ComputationFailed, match="out of range"):
        solve(points, mode="exact")


def test_algebraic_limiting_abscissa_sweep():
    sweep = experiment(mode="exact", steps=2, seconds=150)
    assert sweep["stop"] == "complete" and sweep["t"] == LIMIT_X
    for row, report in zip(sweep["rows"], sweep["reports"]):
        assert report["input"][2][0] == LIMIT_X
        p = isolate(report, "coverage")
        assert p.degree() == row["degree"] == 8
        assert row["matchingStrategies"] == ["rotation"]
        lo, hi = map(sp.Rational, report["roots"]["coverage"]["isolation"])
        assert hi - lo <= sp.Rational(1, 2**128)
        assert (18 - 7 * lo) ** 2 < 128  # Exact separation from K
        # Independent formula and minimal polynomial, including the
        # choice of the real root rather than a different conjugate.
        d = (1 + 2 * sp.sqrt(2)) / 7
        b = sp.sqrt(d**2 + sp.Rational(row["h"]) ** 2)
        z = sp.sqrt(2 * b * (d + b)) / (1 + b) ** 2
        rotation = 4 * z / (1 + 2 * z)
        x = p.gens[0]
        assert sp.Poly(sp.minimal_polynomial(rotation, x), x).monic() == p.monic()
        assert (rotation - lo).is_positive and (hi - rotation).is_positive
        assert 0.03 < row["scaledGap"] < 0.04
    assert verify_export(sweep) == "cas-exact (2 heights)"
