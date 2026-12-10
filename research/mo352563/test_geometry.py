"""Independent geometric checks and exact regression certificates."""

from itertools import product
from math import hypot, sqrt
from random import Random

import numpy as np
import pytest
from scipy.spatial.distance import pdist

from experiments import actual, bisector, glide, rotation, scores
from paper_exact import T, global_check, local_check
from solver import (Q, Chart, area2, certify, charts, enclosure, fixed, hull,
                    matrix, minkowski, parts, rational, simplex_max, triangle, verify)


def test_paper_certificate():
    assert global_check() == (336, 2)
    assert local_check() == (36, 4)


def test_degenerate_inputs():
    with pytest.raises(ValueError):
        certify(T, limit=23)
    with pytest.raises(ValueError):
        certify(T, tolerance=0)
    for h in (Q(0), Q(-1)):
        with pytest.raises(ValueError):
            certify(triangle(Q(1, 2), h))


def test_symmetric_case():
    tri = triangle(Q(1, 2), Q(3, 4))
    result, _ = fixed(tri, Chart(0, 1, -1, -1), Q(1, 2), Q(0))
    assert result.coverage == 1
    verify(tri, result)


def test_reconstruction():
    rng = Random(352563)
    for t, h in [(.42, .67), (.5, .5), (.45308183932, .001)] + [
        (x, rng.uniform(.01, .999)*sqrt(x*(2-x))) for x in
        (rng.uniform(.02, .5) for _ in range(60))
    ]:
        a, b = hypot(t, h), hypot(1-t, h)
        z = sqrt(b*((1+b)**2-a*a))/(1+b)**2
        pairs = [(bisector(t, h), 2*a/(a+b)), (rotation(t, h), 4*z/(1+2*z)),
                 (glide(t, h), 4*a/(3*a+b)), (glide(t, h, 1), 4*b/(3*b+1))]
        for pair, expected in pairs:
            assert actual(t, h, pair) == pytest.approx(expected, abs=1e-11)
            # Pairwise distances are independent of cyclic order and reflection.
            assert np.allclose(np.sort(pdist(pair[0])), np.sort(pdist(pair[1])), atol=1e-11)
        bound = max(2/(3-2*t), *(v for _, v in pairs))
        assert bound > (18-8*sqrt(2))/7
    assert np.allclose(scores(.42, .67), [.943102947707, .925925925926, .95080346709])


def test_mixed_matrix_against_direct_hulls():
    # Includes collapsed reference triangles, both determinants and four charts.
    for chart, s, q in product(charts(), (Q(0), Q(1, 3), Q(1)), (Q(-1), Q(0), Q(2, 7))):
        u, v, rot, _, _ = parts(T, chart, s, q)
        g = T, hull(map(rot, T)), minkowski(u, tuple(map(rot, v)))
        m, _ = matrix(T, chart, s, q)
        for i, x in enumerate(g):
            for j, y in enumerate(g):
                assert 2*m[i][j] == area2(minkowski(x, y)) - area2(x) - area2(y)
        val, weights = simplex_max(m)
        assert sum(weights) == 1 and min(weights) >= 0
        # A global optimality certificate via first variation.
        for row in m:
            assert sum(a*b for a, b in zip(row, weights)) <= val
        witness, _ = fixed(T, chart, s, q)
        verify(T, witness)


def test_enclosures_cover_endpoint_witnesses():
    for tri in (T, triangle(Q(-1, 3), Q(4, 9)), triangle(Q(9, 20), Q(1, 1000))):
        for ch in charts():
            for c in (Q(-1), Q(0)):
                box = ch, Q(0), Q(1, 2), c, c + Q(1, 8)
                _, upper = enclosure(tri, box)
                for s, q in product(box[1:3], box[3:]):
                    witness, _ = fixed(tri, ch, s, q)
                    assert witness.coverage <= upper
                    verify(tri, witness)


def test_budget_and_global_gap():
    coarse, upper, count = certify(T, Q(1, 10**12), limit=24)
    assert count == 24 and coarse.coverage <= upper <= 1
    exact2 = Q(7853, 6253)
    fine, upper, _ = certify(T, Q(1, 10**10))
    assert upper - fine.coverage <= Q(1, 10**10)
    assert (4/upper-3)**2 <= exact2 <= (4/fine.coverage-3)**2
    thin = triangle(rational(".45308183932"), Q(1, 1000))
    w, v, _ = certify(thin, Q(1, 10**6), limit=5000)
    assert v - w.coverage <= Q(1, 10**6)
    assert .95518 < float(w.coverage) <= float(v) < .95519
