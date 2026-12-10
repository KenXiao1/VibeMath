"""A finite exact certificate of optimality for Nandakumar's example.

The global part uses rational boxes. Four small rectangles at the maximizing
directions use Q(r), r^2=7853/6253. A zero coefficient is allowed at the peak.
"""

import sympy as sp

from solver import Chart, Q, bern, charts, dot, enclosure, sub, triangle

R2 = Q(7853, 6253)
FIELD = sp.QQ.algebraic_field(sp.sqrt(sp.Rational(7853, 6253)))
R = FIELD.unit
CHART = Chart(0, 1, -1, -1)
T = triangle(Q(42, 100), Q(67, 100))
SBOX = (Q(46, 100), Q(48, 100))
QBOX = (Q(7, 100), Q(9, 100))


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def alg(x):
    return FIELD.convert(sp.Rational(str(x)))


def nonnegative(x):
    """Order in the real embedding r>0 by one exact squaring."""
    a, b = ([sp.QQ.zero] * 2 + x.to_list())[-2:]
    if a == 0:
        return b >= 0
    if a > 0:
        return b >= 0 or a*a * 7853 >= b*b * 6253
    return b >= 0 and b*b * 6253 >= a*a * 7853


def global_check():
    stack = [(chart, Q(0), Q(1), Q(q), Q(q+1)) for chart in charts() for q in (-1, 0)]
    tested = local = 0
    while stack:
        box = stack.pop()
        chart, a, b, c, d = box
        tested += 1
        if (chart == CHART and SBOX[0] <= a and b <= SBOX[1]
                and QBOX[0] <= c and d <= QBOX[1]):
            local += 1
            continue
        _, upper = enclosure(T, box)
        # upper <= 4/(3+r); the squared quantity is positive since upper <= 1.
        if (4/upper - 3)**2 >= R2:
            continue
        require(b-a > Q(1, 2**20), f"undecided global box {box}")
        s, q = (a+b)/2, (c+d)/2
        for left, right in ((a, s), (s, b)):
            for low, high in ((c, q), (q, d)):
                stack.append((chart, left, right, low, high))
    return tested, local


def local_check():
    t, h = map(alg, T[2])
    one, zero = FIELD.one, FIELD.zero
    s_star = one / (1 + R)
    q_star = (s_star - t) / h
    w = (R-1) / (2*R)
    target = h * (3+R) / 2
    require(nonnegative(w) and nonnegative(1-w), "inadmissible weights")

    def grid(bounds, centre, side):
        end = alg(bounds[side])
        require(nonnegative((2*side-1)*(end-centre)), "peak outside rectangle")
        return centre, (centre + end)/2, end

    def edge_normals(poly):
        # Both triangles here have CCW vertex order inherited from T.
        return tuple((y[1]-x[1], x[0]-y[0]) for x, y in zip(poly, poly[1:]+poly[:1]))

    nt = edge_normals(((zero, zero), (one, zero), (t, h)))

    def numerator(s, q, si, qi):
        # Freeze a choice of supporting vertex for each normal. These choices
        # only have to give lower bounds, not actual contacts on the full box.
        den = 1 + q*q
        u = ((zero, zero), (s, zero), (t, h))
        v = ((s, zero), (one, zero), (t, h))
        rv = tuple(((q*q-1)*x - 2*q*y, -2*q*x + (1-q*q)*y) for x, y in v)
        m02 = h*den + sum(dot(n, rv[j]) for n, j in zip(nt, (1, 2, 1+qi)))
        m22 = h*den + 2*sum(dot(n, rv[j]) for n, j in
                            zip(edge_normals(u), (1, 2*si, 1+qi)))
        return (h*w*w - target)*den + 2*w*(1-w)*m02 + (1-w)**2*m22

    total = zeros = 0
    for si, qi in ((0, 0), (0, 1), (1, 0), (1, 1)):
        rows = [bern(tuple(numerator(s, q, si, qi) for q in grid(QBOX, q_star, qi)))
                for s in grid(SBOX, s_star, si)]
        for col in zip(*rows):
            for coefficient in bern(col):
                require(nonnegative(coefficient), f"negative coefficient in quadrant {si},{qi}")
                zeros += coefficient == zero
                total += 1
    return total, zeros


if __name__ == "__main__":
    print("Global boxes and boxes delegated to local check:", global_check())
    print("Local coefficients and exact zeros:", local_check())
    print("Sharp coverage = 4/(3+sqrt(7853/6253)) by the matching glide in proof.md")
