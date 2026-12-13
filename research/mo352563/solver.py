"""Two-direction solver for MO 352563.

All geometric and bounding operations use FLINT rational arithmetic. The CLI
accepts the apex x and altitude above [(0,0),(1,0)] as fractions or decimals.
See proof.md for the exact algebraic selection rule and the error certificate.
"""

import argparse
import heapq
from fractions import Fraction
from itertools import combinations, product
from typing import NamedTuple

from flint import fmpq as Q


def rational(value):
    if isinstance(value, Q):
        return value
    f = Fraction(value)
    return Q(f.numerator, f.denominator)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def sub(x, y):
    return x[0] - y[0], x[1] - y[1]


def mul(c, x):
    return c * x[0], c * x[1]


def dot(x, y):
    return x[0] * y[0] + x[1] * y[1]


def cross(x, y):
    return x[0] * y[1] - x[1] * y[0]


def area2(polygon):
    return sum(cross(x, y) for x, y in zip(polygon, polygon[1:] + polygon[:1]))


def normals(polygon):
    """Outward normals weighted by edge length, also for a collapsed triangle."""
    orient = 1 if area2(polygon) >= 0 else -1
    return tuple((orient * (y[1] - x[1]), orient * (x[0] - y[0]))
                 for x, y in zip(polygon, polygon[1:] + polygon[:1]))


def hull(points):
    points = sorted(set(points))
    if len(points) < 2:
        return tuple(points)

    def chain(seq):
        stack = []
        for z in seq:
            while len(stack) > 1 and cross(sub(stack[-1], stack[-2]), sub(z, stack[-2])) <= 0:
                stack.pop()
            stack.append(z)
        return stack[:-1]

    return tuple(chain(points) + chain(reversed(points)))


def minkowski(p, q):
    return hull(add(x, y) for x in p for y in q)


def anchor(poly, tri, i):
    """Translate poly to touch both sides at the corner indexed by i."""
    base = tri[i]
    a, b = normals(tri)[i - 1], normals(tri)[i]
    c = dot(a, base) - max(dot(a, v) for v in poly)
    e = dot(b, base) - max(dot(b, v) for v in poly)
    offset = mul(1 / cross(a, b), (b[1] * c - a[1] * e, a[0] * e - b[0] * c))
    return tuple(add(v, offset) for v in poly)


def quad(m, w):
    return sum(x * dot3(row, w) for x, row in zip(w, m))


def dot3(x, y):
    return x[0] * y[0] + x[1] * y[1] + x[2] * y[2]


def face_systems(m):
    """Yield (support, bordered determinant, weights) for all seven systems.

    None denotes a singular system. Negative weights are left visible to
    inspectors but must be discarded when taking the maximum.
    """
    zero, one = Q(0), Q(1)
    for i in range(3):
        yield (i,), one, tuple(one if i == j else zero for j in range(3))
    for i, j in combinations(range(3), 2):
        den = m[i][i] + m[j][j] - 2 * m[i][j]
        if den:
            t = (m[j][j] - m[i][j]) / den
            w = [zero] * 3
            w[i], w[j] = t, 1 - t
            yield (i, j), den, tuple(w)
        else:
            yield (i, j), den, None
    a, b, c = m[0]
    _, e, f = m[1]
    g = m[2][2]
    u, v, w = a - 2*c + g, b - c - f + g, e - 2*f + g
    det = u*w - v*v
    if det:
        x = ((g-c)*w - (g-f)*v) / det
        y = ((g-f)*u - (g-c)*v) / det
        yield (0, 1, 2), det, (x, y, 1-x-y)
    else:
        yield (0, 1, 2), det, None


def simplex_max(m):
    """Maximum of w' m w on the closed simplex. Singular faces reduce to edges."""
    return max((quad(m, w), w) for _, _, w in face_systems(m)
               if w is not None and min(w) >= 0)


class Chart(NamedTuple):
    i: int
    j: int
    sign: int
    det: int


def charts():
    # Reversing the labels of the copies replaces Q by its inverse.
    return (Chart(i, j, sign, det) for (i, j), sign, det in
            product(combinations(range(3), 2), (-1, 1), (-1, 1)))


def parts(tri, chart, s, q):
    """U, V in a fixed cyclic order and the map R = Q^t (see proof.md)."""
    i, j, sign, det = chart
    k = 3 - i - j
    z = add(mul(1-s, tri[i]), mul(s, tri[j]))
    u = tuple(z if l == j else tri[l] for l in range(3))
    v = tuple(z if l == i else tri[l] for l in range(3))
    c, sn = sign * (1 - q*q) / (1 + q*q), sign * 2*q / (1 + q*q)

    def rot(p):
        return c*p[0] - det*sn*p[1], sn*p[0] + det*c*p[1]

    def inverse(p):
        return c*p[0] + sn*p[1], det*(-sn*p[0] + c*p[1])

    return u, v, rot, inverse, k


def matrix(tri, chart, s, q, contacts=None):
    """Twice the mixed area matrix. Frozen supporting vertices give lower bounds."""
    u, v, rot, _, _ = parts(tri, chart, s, q)
    a = area2(tri)
    nt = normals(tri)
    rt, rv = tuple(map(rot, tri)), tuple(map(rot, v))
    rn = tuple(map(rot, nt))
    # T is CCW. U is obtained by replacing a vertex without reversing order,
    # so its raw edge normals vary affinely even at s = 0.
    selected = []
    fixed = iter(contacts) if contacts is not None else None

    def mixed(n, p):
        total = Q(0)
        for normal in n:
            if fixed is None:
                index = max(range(3), key=lambda j: dot(normal, p[j]))
                selected.append(index)
            else:
                index = next(fixed)
            total += dot(normal, p[index])
        return total

    b = mixed(nt, rt)
    c = a + mixed(nt, rv)
    f = a + mixed(rn, u)
    g = a + 2 * mixed(normals(u), rv)
    return ((a, b, c), (b, a, f), (c, f, g)), tuple(selected)


class Witness(NamedTuple):
    coverage: Q
    chart: Chart
    s: Q
    q: Q
    weights: tuple

    def polygons(self, tri):
        u, v, rot, inverse, _ = parts(tri, self.chart, self.s, self.q)
        gv = minkowski(u, tuple(map(rot, v)))
        generators = tri, tuple(map(rot, tri)), gv
        poly = ((Q(0), Q(0)),)
        for weight, vertices in zip(self.weights, generators):
            poly = minkowski(poly, tuple(mul(weight, x) for x in vertices))
        k = tuple(mul(self.coverage / 2, x) for x in poly)
        return anchor(k, tri, self.chart.i), anchor(tuple(map(inverse, k)), tri, self.chart.j)


def fixed(tri, chart, s, q):
    m, contacts = matrix(tri, chart, s, q)
    value, weights = simplex_max(m)
    return Witness(2 * area2(tri) / value, chart, s, q, weights), contacts


def bern(v):
    """Three values at 0, 1/2, 1 to quadratic Bernstein coefficients."""
    a, b, c = v
    return a, 2*b - (a+c)/2, c


def enclosure(tri, box, *, choose_axis=False):
    """Rational lower witness and global upper bound over the entire box."""
    chart, s0, s1, q0, q1 = box
    ss = s0, (s0+s1)/2, s1
    qq = q0, (q0+q1)/2, q1
    witness, contacts = fixed(tri, chart, ss[1], qq[1])
    den = bern(tuple(1 + q*q for q in qq))
    # The two individual fitting constraints alone also give a bound, uniform
    # over all separators. Use weights (1/2, 1/2, 0) and the same frozen contacts.
    fit = []
    rows = []
    for s in ss:
        vals = []
        for q in qq:
            m, _ = matrix(tri, chart, s, q, contacts)
            vals.append((1 + q*q) * quad(m, witness.weights))
            if s == ss[0]:
                fit.append((1 + q*q) * (m[0][0] + m[0][1]) / 2)
        rows.append(bern(vals))
    bound = min(min(bern(col))/d for col, d in zip(zip(*rows), den))
    bound = max(bound, min(num/d for num, d in zip(bern(fit), den)))
    upper = Q(1) if bound <= 0 else min(Q(1), 2*area2(tri)/bound)
    if upper < witness.coverage:
        raise ArithmeticError("enclosure excludes its own witness")
    if choose_axis:
        # Compare variation in each direction using the same supporting
        # polynomial. This only affects the search order, never acceptance.
        coeffs = [tuple(x / d for x in bern(col)) for col, d in zip(zip(*rows), den)]
        variation_s = max(max(col) - min(col) for col in coeffs)
        variation_q = max(max(row) - min(row) for row in zip(*coeffs))
        return witness, upper, variation_q >= variation_s
    return witness, upper


def verify(tri, witness):
    """Independent exact half-plane, separation, congruence and shoelace checks."""
    p, q = witness.polygons(tri)
    _, _, rot, _, k = parts(tri, witness.chart, witness.s, witness.q)
    diffs = {sub(x, rot(y)) for x, y in zip(p, q)}
    if len(diffs) != 1:
        raise ArithmeticError("motion mismatch")
    if any(dot(n, sub(x, y)) > 0 for x in p + q for y, n in zip(tri, normals(tri))):
        raise ArithmeticError("outside triangle")
    i, j = witness.chart.i, witness.chart.j
    z = add(mul(1-witness.s, tri[i]), mul(witness.s, tri[j]))
    edge = sub(z, tri[k])
    def side(x):
        return cross(edge, sub(x, tri[i])) * cross(edge, sub(tri[j], tri[i]))

    if max(map(side, p)) > min(map(side, q)):
        raise ArithmeticError("missing separator")
    if not (abs(area2(p)) == abs(area2(q)) == witness.coverage * area2(tri) / 2 > 0):
        raise ArithmeticError("area mismatch")
    return p, q


def certify(tri, tolerance=Q(1, 1000), limit=100_000):
    """Best-first subdivision. A budget stop returns the actual bracket."""
    if len(tri) != 3 or any(len(v) != 2 for v in tri):
        raise ValueError("need three two-dimensional vertices")
    tri = tuple((rational(x), rational(y)) for x, y in tri)
    tolerance = rational(tolerance)
    if limit < 24:
        raise ValueError("at least 24 boxes are needed for the initial cover")
    if area2(tri) <= 0 or tolerance <= 0:
        raise ValueError("need a counterclockwise triangle and positive tolerance")
    queue, best, count = [], None, 0

    def insert(box):
        nonlocal best, count
        witness, upper, split_q = enclosure(tri, box, choose_axis=True)
        count += 1
        if best is None or witness.coverage > best.coverage:
            best = witness
        if upper > best.coverage:
            heapq.heappush(queue, (-upper, count, box, split_q))

    for chart in charts():
        # Splitting at zero makes every denominator Bernstein coefficient positive.
        for q0 in (-1, 0):
            insert((chart, Q(0), Q(1), Q(q0), Q(q0+1)))
    # Keep both widths vanishing on any infinite branch, including ties.
    while queue and -queue[0][0] > best.coverage + tolerance and count + 2 <= limit:
        _, _, (chart, a, b, c, d), split_q = heapq.heappop(queue)
        s, q = (a+b)/2, (c+d)/2
        if (d-c)**2 > 256*(b-a):
            split_q = True
        if (b-a)**2 > 256*(d-c):
            split_q = False
        if split_q:
            insert((chart, a, b, c, q))
            insert((chart, a, b, q, d))
        else:
            insert((chart, a, s, c, d))
            insert((chart, s, b, c, d))
    upper = max(best.coverage, -queue[0][0]) if queue else best.coverage
    verify(tri, best)
    return best, upper, count


def triangle(t, h):
    return ((Q(0), Q(0)), (Q(1), Q(0)), (rational(t), rational(h)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=rational)
    parser.add_argument("h", type=rational)
    parser.add_argument("--gap", type=rational, default=Q(1, 1000))
    parser.add_argument("--limit", type=int, default=100_000)
    parser.add_argument("--vertices", action="store_true")
    args = parser.parse_args()
    tri = triangle(args.x, args.h)
    best, upper, count = certify(tri, args.gap, args.limit)
    print(f"boxes={count}  requested gap met={upper - best.coverage <= args.gap}")
    print(f"exact lower = {best.coverage}\nexact upper = {upper}")
    print(f"approximately [{float(best.coverage):.12f}, {float(upper):.12f}]")
    print(f"{best.chart}, s={best.s}, q={best.q}")
    if args.vertices:
        for poly in best.polygons(tri):
            print(" ".join(f"({x},{y})" for x, y in poly))
