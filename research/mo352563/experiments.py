"""Reproduce the published restricted searches and compute rigorous thin brackets.

The third method is an explicit reconstruction from the drawings, since the
paper does not specify its grid, trimming, or expansion algorithm.
"""

from math import hypot, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import differential_evolution, root
from shapely.geometry import MultiPoint, Polygon

from solver import Q, certify, rational, triangle


def scores(t, h):
    """Return the best of each set of three candidate vertex choices."""
    a, b = np.hypot(t, h), np.hypot(1-t, h)
    c = np.ones_like(a)

    def families(u, v, w):
        # u <= v are the incident sides. w is the opposite side.
        z = np.sqrt(np.maximum(0, u*v*((u+v)**2-w*w))) / (u+v)**2
        # An exterior altitude foot is not a quadrilateral of Figure 1.
        valid = v*v - u*u <= w*w
        return np.array([2*u/(u+v), np.where(valid, 2*w*w/(2*w*w+v*v-u*u), 0),
                         4*z/(1+2*z)])

    return np.maximum.reduce([families(a, b, c), families(a, c, b), families(b, c, a)])


def lattice(n):
    # Test membership with integers, including the circular arc.
    x, y = np.meshgrid(np.arange(1, n//2+1), np.arange(1, n+1))
    keep = x*(2*n-x) >= y*y
    t, h = x[keep]/n, y[keep]/n
    for row in np.maximum.accumulate(scores(t, h)):
        i = np.argmin(row)
        yield float(t[i]), float(h[i]), float(row[i])


def continuous():
    for k in range(1, 4):
        def objective(z):
            t, h = z
            if t*(2-t) < h*h:
                return 2.0
            return max(scores(t, h)[:k])

        result = differential_evolution(objective, [(1e-7, .5), (0, .867)],
                                        seed=3, tol=1e-12)
        yield *map(float, result.x), float(result.fun)


def polygon(points):
    return np.asarray(MultiPoint(points).convex_hull.exterior.coords[:-1])


def bisector(t, h):
    apex = np.array([t, h])
    a, b = hypot(t, h), hypot(1-t, h)
    z = np.array([a/(a+b), 0])
    return np.array([apex, [0, 0], z]), np.array([apex, apex + a/b*([1, 0]-apex), z])


def rotation(t, h):
    """Section 2.3 with the right-hand vertex at the origin of the ray frame."""
    b = hypot(1-t, h)
    e0, e2 = np.array([-1., 0.]), np.array([t-1, h])/b
    D = np.linalg.norm(e0+e2)
    e1 = (e0+e2)/D
    N = (1+b)**2 + 2*D*b
    k = D*b*(1-b)/N
    p, m = (1+b)/(D*b), D/(1+b)
    L, z, top = 1/p+(1+m)*k, D*b*(1+b)/N, (1-k)/p
    xy = np.array([[(D+1)*k, 0], [L, 0], [1-p*z, z], [k, top], [k, k]])
    origin = np.array([1., 0.])
    return polygon(origin + xy @ [e0, e1]), polygon(origin + (xy-k) @ [e1, e2])


def glide(t, h, vertex=2):
    tri = np.array([[0., 0.], [1., 0.], [t, h]])
    origin = tri[vertex]
    rays = np.delete(tri, vertex, axis=0) - origin
    lengths = np.linalg.norm(rays, axis=1)
    order = np.argsort(lengths)
    short, long = lengths[order]
    frame = rays[order] * (short/lengths[order])[:, None]
    r = long/short
    k = (r-1)/(r+3)
    xy = np.array([[0, 0], [1, 0], [(r+2)/(r+3), r/(r+3)],
                   [2/(r+3), (r+1)/(r+3)], [0, k]])
    return polygon(origin+xy@frame), polygon(origin+(xy[:, ::-1]+[0, 2*k])@frame)


def actual(t, h, pair):
    """Independent polygon check, in ordinary physical coordinates."""
    tri = Polygon([(0, 0), (1, 0), (t, h)])
    p, q = map(Polygon, pair)
    tol = tri.area * 1e-10
    if p.difference(tri).area + q.difference(tri).area > tol or p.intersection(q).area > tol:
        raise ValueError("invalid numerical placement")
    if abs(p.area - q.area) > tol:
        raise ValueError("unequal areas")
    return (p.area + q.area)/tri.area


def picture():
    import matplotlib.pyplot as plt
    from matplotlib.patches import Polygon as Patch

    t, h = .42, .67
    fig, axes = plt.subplots(1, 3, figsize=(12, 3.8), layout="constrained")
    tri = [(0, 0), (1, 0), (t, h)]
    for ax, fn, title in zip(axes, (bisector, rotation, glide),
                            ("Angle bisector", "Half-angle rotation", "Optimal glide reflection")):
        p, q = fn(t, h)
        ax.add_patch(Patch(tri, facecolor="#ffd79d", edgecolor="none"))
        for piece, color in zip((p, q), ("#136b73", "#8dc7c4")):
            ax.add_patch(Patch(piece, facecolor=color, edgecolor="#183b45", linewidth=1))
        ax.add_patch(Patch(tri, facecolor="none", edgecolor="#183b45", linewidth=1.5))
        ax.text(.50, -.07, f"{100*actual(t, h, (p,q)):.5f}% covered", ha="center",
                color="#173943", fontsize=12)
        ax.set_title(title, fontsize=13, color="#173943", pad=6)
        ax.set(xlim=(-.04, 1.04), ylim=(-.1, .73), aspect="equal")
        ax.axis("off")
    fig.savefig(Path(__file__).with_name("example.png"), dpi=175, bbox_inches="tight")


if __name__ == "__main__":
    for n in (100, 1000, 2000):
        for i, result in enumerate(lattice(n), 1):
            print(f"lattice 1/{n}, methods 1 through {i}:", result)
    for i, result in enumerate(continuous(), 1):
        print(f"continuous search, methods 1 through {i}:", result)
    triple = root(lambda z: np.diff(scores(*z)), [.45, .53])
    if not triple.success:
        raise RuntimeError(triple.message)
    print("triple", triple.x, scores(*triple.x))
    print("published example, methods 1, 2, reconstructed 3", scores(.42, .67))
    for fn in (bisector, rotation, glide):
        print(fn.__name__, actual(.42, .67, fn(.42, .67)))
    print("thin limit", (18-8*sqrt(2))/7)
    for n in (10, 100, 1000, 10000):
        tri = triangle(rational(".45308183932"), Q(1, n))
        result, upper, boxes = certify(tri, Q(1, 10**7))
        if upper-result.coverage > Q(1, 10**7):
            raise RuntimeError("box budget exhausted")
        scale = 10**10
        lower = (result.coverage*scale).floor()
        higher = (upper*scale).ceil()
        print(f"h=1/{n}, {boxes} boxes, outward bracket [{int(lower)/scale:.10f}, {int(higher)/scale:.10f}]")
    picture()
