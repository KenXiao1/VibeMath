"""Generate the figures of paper.tex from exact formulas.

Run from the repository root:

    uv run --locked python research/mo352563/paper/gen_figures.py

It writes TikZ fragments and one PDF into research/mo352563/paper/figures/,
and checks every construction it draws: both pieces lie in the triangle,
their interiors are disjoint, and the covered fraction equals the formula.
"""

from math import cos, sqrt
from pathlib import Path

import matplotlib

matplotlib.use("pdf")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.colors import ListedColormap
from shapely import affinity
from shapely.geometry import Polygon, box

OUT = Path(__file__).resolve().parent / "figures"
OUT.mkdir(exist_ok=True)

D_STAR = (1 + 2 * sqrt(2)) / 7
K = 2 / (1 + 2 * D_STAR)
BIG = 10.0


def halfplane(a, b, c):
    """{(x, y) : a x + b y <= c} intersected with a large box."""
    pts = []
    corners = [(-BIG, -BIG), (BIG, -BIG), (BIG, BIG), (-BIG, BIG)]
    n = len(corners)
    for i in range(n):
        p, q = corners[i], corners[(i + 1) % n]
        fp = a * p[0] + b * p[1] - c
        fq = a * q[0] + b * q[1] - c
        if fp <= 0:
            pts.append(p)
        if fp * fq < 0:
            s = fp / (fp - fq)
            pts.append((p[0] + s * (q[0] - p[0]), p[1] + s * (q[1] - p[1])))
    return Polygon(pts)


def clip(*planes):
    poly = box(-BIG, -BIG, BIG, BIG)
    for a, b, c in planes:
        poly = poly.intersection(halfplane(a, b, c))
    return poly


def coords(poly):
    xs, ys = poly.exterior.coords.xy
    return list(zip(xs, ys))[:-1]


def tikz_poly(poly, style, scale=1.0):
    pts = " -- ".join(f"({x * scale:.4f},{y * scale:.4f})" for x, y in coords(poly))
    return f"  \\path[{style}] {pts} -- cycle;\n"


def check(tri, first, second, expected, name, tol=1e-9):
    assert first.difference(tri).area < tol, name
    assert second.difference(tri).area < tol, name
    assert first.intersection(second).area < tol, name
    assert abs(first.area - second.area) < tol, name
    cov = 2 * first.area / tri.area
    assert abs(cov - expected) < 1e-7, (name, cov, expected)
    return cov


# ---------------------------------------------------------------- constructions


def reflection(t, h):
    tri = Polygon([(0, 0), (1, 0), (t, h)])
    c = 2 / (3 - 2 * t)
    mirror = affinity.affine_transform(tri, [-1, 0, 0, 1, c, 0])
    cap = tri.intersection(mirror)
    first = cap.intersection(halfplane(1, 0, c / 2))
    second = affinity.affine_transform(first, [-1, 0, 0, 1, c, 0])
    cov = check(tri, first, second, c, "reflection")
    return tri, first, second, mirror, c, cov


def glide_at(V, P, Q):
    """Glide at vertex V, shorter side V->P, longer side V->Q."""
    V, P, Q = map(np.array, (V, P, Q))
    a = np.linalg.norm(P - V)
    b = np.linalg.norm(Q - V)
    r = b / a
    u1, u2 = (P - V) / a, (Q - V) / b
    k = (r - 1) / (r + 3)
    uv = [(0, 0), (1, 0), ((r + 2) / (r + 3), r / (r + 3)), (2 / (r + 3), (r + 1) / (r + 3)), (0, k)]
    pt = lambda u, v: tuple(V + a * (u * u1 + v * u2))
    first = Polygon([pt(u, v) for u, v in uv])
    second = Polygon([pt(v, u + 2 * k) for u, v in uv])
    tri = Polygon([tuple(V), tuple(P), tuple(Q)])
    cov = check(tri, first, second, 4 / (3 + r), "glide")
    sep = (pt(0, k), pt((r - k) / (r + 1), (r - k) / (r + 1) + k))
    return tri, first, second, cov, sep, (u1, u2, a)


def rotation(t, h):
    """Half-angle rotation at B = (1, 0), with |BA| = 1 and |BC| = b."""
    B = np.array([1.0, 0.0])
    A = np.array([0.0, 0.0])
    C = np.array([t, h])
    b = np.linalg.norm(C - B)
    e0 = A - B
    e2 = (C - B) / b
    D = np.linalg.norm(e0 + e2)
    e1 = (e0 + e2) / D
    N = (1 + b) ** 2 + 2 * D * b
    k = D * b * (1 - b) / N
    p = (1 + b) / (D * b)
    m = D / (1 + b)
    L = 1 / p + (1 + m) * k
    xy = clip((0, -1, 0), (-1, 0, -k), (-1, -D, -(D + 1) * k), (1, p, 1), (1, m, L))
    first = Polygon([tuple(B + x * e0 + y * e1) for x, y in coords(xy)])
    second = Polygon([tuple(B + (x - k) * e1 + (y - k) * e2) for x, y in coords(xy)])
    tri = Polygon([tuple(A), tuple(B), tuple(C)])
    H = 4 * D * b / N
    cov = check(tri, first, second, H, "rotation")
    sep = (tuple(B - k * e2), tuple(B - k * e2 + 0.9 * e1))
    return tri, first, second, cov, sep, (e0, e1, e2, k)


def scores(t, h):
    a = np.sqrt(t**2 + h**2)
    b = np.sqrt((1 - t) ** 2 + h**2)
    P = 2 / (3 - 2 * t)
    G = np.maximum(4 * a / (3 * a + b), 4 * b / (3 * b + 1))
    D = np.sqrt(2 * (1 + (1 - t) / b))
    H = 4 * D * b / ((1 + b) ** 2 + 2 * D * b)
    return P, G, H


# ---------------------------------------------------------------- TikZ output

PIECE1 = "fill=piece1!30, draw=piece1!90!black, line width=0.6pt"
PIECE2 = "fill=piece2!30, draw=piece2!90!black, line width=0.6pt"
TRI = "draw=black, line width=0.8pt"


def write(name, body):
    (OUT / name).write_text(body)


def example_packings():
    """Figure 1: the three packings of Nandakumar's example triangle."""
    t, h = 0.42, 0.67
    S = 3.6
    parts = []
    tri, f, s, mirror, c, cov_r = reflection(t, h)
    tri_g, fg, sg, cov_g, sep_g, _ = glide_at((t, h), (0, 0), (1, 0))
    tri_h, fh, sh, cov_h, sep_h, _ = rotation(t, h)
    for i, (first, second, cov, title, sep) in enumerate([
        (f, s, cov_r, "perpendicular reflection", ((c / 2, 0), (c / 2, h))),
        (fg, sg, cov_g, "angle-bisector glide", sep_g),
        (fh, sh, cov_h, "half-angle rotation", sep_h),
    ]):
        dx = i * 4.3
        body = f"\\begin{{scope}}[xshift={dx}cm]\n"
        body += tikz_poly(tri, "fill=waste!35", S)
        body += tikz_poly(first, PIECE1, S)
        body += tikz_poly(second, PIECE2, S)
        body += tikz_poly(tri, TRI, S)
        (x0, y0), (x1, y1) = sep
        body += (f"  \\draw[sepline] ({x0 * S:.4f},{y0 * S:.4f}) -- ({x1 * S:.4f},{y1 * S:.4f});\n")
        body += f"  \\node[below, align=center, font=\\small] at ({S / 2:.3f},-0.1) {{{title}\\\\ coverage ${cov:.4f}$}};\n"
        body += "\\end{scope}\n"
        parts.append(body)
    write("example.tex", "".join(parts))
    return cov_r, cov_g, cov_h


def reflection_figure():
    t, h = 0.3, 0.75
    S = 6.0
    tri, f, s, mirror, c, cov = reflection(t, h)
    body = tikz_poly(mirror, "draw=black!55, dashed, line width=0.6pt", S)
    body += tikz_poly(f, PIECE1, S)
    body += tikz_poly(s, PIECE2, S)
    body += tikz_poly(tri, TRI, S)
    body += f"  \\draw[sepline] ({c / 2 * S:.4f},-0.25) -- ({c / 2 * S:.4f},{h * S + 0.25:.4f});\n"
    body += f"  \\node[below, font=\\small] at ({c / 2 * S:.4f},-0.25) {{$x=c/2$}};\n"
    body += f"  \\node[above right, font=\\small] at (0,0) {{$(0,0)$}};\n  \\node[below] at ({S:.4f},0) {{$(1,0)$}};\n"
    body += f"  \\node[above left] at ({t * S:.4f},{h * S:.4f}) {{$(t,h)$}};\n"
    body += f"  \\node[above right] at ({(c - t) * S:.4f},{h * S:.4f}) {{$(c-t,h)$}};\n"
    body += f"  \\node[below] at ({c * S:.4f},0) {{$(c,0)$}};\n  \\node[below] at ({(c - 1) * S:.4f},0) {{$(c-1,0)$}};\n"
    write("reflection.tex", body)


def glide_figure():
    V, P, Q = (0.0, 0.0), (1.0, 0.0), (0.55, 1.3)  # V at the origin, short side along the x axis
    S = 4.0
    tri, f, s, cov, sep, (u1, u2, a) = glide_at(V, P, Q)
    body = tikz_poly(f, PIECE1, S) + tikz_poly(s, PIECE2, S) + tikz_poly(tri, TRI, S)
    (x0, y0), (x1, y1) = sep
    body += f"  \\draw[sepline] ({x0 * S:.4f},{y0 * S:.4f}) -- ({x1 * S:.4f},{y1 * S:.4f}) node[right, font=\\small] {{$v-u=k$}};\n"
    bis = (u1 + u2) / np.linalg.norm(u1 + u2)
    body += f"  \\draw[black!50, dotted, line width=0.7pt] (0,0) -- ({bis[0] * S * 0.95:.4f},{bis[1] * S * 0.95:.4f}) node[above left, font=\\small] {{bisector}};\n"
    body += "  \\node[below left] at (0,0) {$V$};\n"
    body += f"  \\node[below] at ({S:.4f},0) {{$u=1$}};\n  \\node[left] at ({Q[0] * S:.4f},{Q[1] * S:.4f}) {{$v=r$}};\n"
    write("glide.tex", body)
    return cov


def rotation_figure():
    t, h = 0.36, 0.5
    S = 6.0
    tri, f, s, cov, sep, (e0, e1, e2, k) = rotation(t, h)
    body = tikz_poly(f, PIECE1, S) + tikz_poly(s, PIECE2, S) + tikz_poly(tri, TRI, S)
    (x0, y0), (x1, y1) = sep
    body += f"  \\draw[sepline] ({x0 * S:.4f},{y0 * S:.4f}) -- ({x1 * S:.4f},{y1 * S:.4f});\n"
    O = np.array([S + 2.3, 0.25])  # inset showing the three unit vectors at B
    for vec, lab, pos in [(e0, "e_0", "below"), (e1, "e_1", "left"), (e2, "e_2", "above")]:
        end = O + 1.3 * vec
        body += f"  \\draw[-{{Stealth[length=5pt]}}, line width=0.8pt] ({O[0]:.4f},{O[1]:.4f}) -- ({end[0]:.4f},{end[1]:.4f}) node[{pos}, font=\\small] {{${lab}$}};\n"
    body += f"  \\fill ({O[0]:.4f},{O[1]:.4f}) circle (1.2pt) node[below right, font=\\small] {{at $B$}};\n"
    body += f"  \\node[below right] at ({S:.4f},0) {{$B$}};\n  \\node[below left] at (0,0) {{$A$}};\n"
    body += f"  \\node[above] at ({t * S:.4f},{h * S:.4f}) {{$C$}};\n"
    write("rotation.tex", body)
    return cov


def thin_figure():
    t = 1 - D_STAR
    h = 0.12
    S = 7.0
    tri, f, s, mirror, c, cov = reflection(t, h)
    body = tikz_poly(f, PIECE1, S) + tikz_poly(s, PIECE2, S) + tikz_poly(tri, TRI, S)
    body += f"  \\node[below left] at (0,0) {{$(0,0)$}};\n  \\node[below right] at ({S:.4f},0) {{$(1,0)$}};\n"
    body += f"  \\node[above] at ({t * S:.4f},{h * S:.4f}) {{$(1-d,h)$}};\n"
    # the same picture stretched vertically, to height 0.45 instead of h
    body += "\\begin{scope}[yshift=-4.4cm]\n"
    stretch = lambda g: affinity.scale(g, 1.0, 0.45 / h, origin=(0, 0))
    body += tikz_poly(stretch(f), PIECE1, S) + tikz_poly(stretch(s), PIECE2, S)
    body += tikz_poly(stretch(tri), TRI, S)
    body += "\\end{scope}\n"
    write("thin.tex", body)
    return cov


def fiber_figure():
    """Schematic for the five-line bound: a completed pair for a horizontal shift with vertical shear.

    The parameters were picked by a coarse search for a large upper piece."""
    E = D_STAR / (1 - D_STAR)
    tent = Polygon([(0, 0), (1, 0), (1 / (1 + E), E / (1 + E))])
    p, lam, delta, gam, c = 0.6, 0.5, 0.3, 0.75, -0.6
    g = [1, 0, gam, 1, -delta, c]  # (x, y) -> (x - delta, y + gam x + c)
    ginv = [1, 0, -gam, 1, delta, -gam * delta - c]
    above = tent.intersection(halfplane(-p, -1, -lam))  # y >= lam - p x
    below = tent.intersection(halfplane(p, 1, lam))
    upper = above.intersection(affinity.affine_transform(below, ginv))
    lower = affinity.affine_transform(upper, g)
    assert lower.difference(below).area < 1e-12 and upper.difference(above).area < 1e-12
    assert upper.area > 0.1
    S = 8.0
    body = tikz_poly(tent, "draw=black, line width=0.8pt", S)
    body += tikz_poly(upper, PIECE1, S) + tikz_poly(lower, PIECE2, S)
    x_end = lam / p + 0.08
    body += f"  \\draw[sepline] (0,{lam * S:.4f}) -- ({x_end * S:.4f},{(lam - p * x_end) * S:.4f}) node[below right, font=\\small] {{$y=\\lambda-px$}};\n"
    x0 = upper.centroid.x + 0.02
    lo, hi = upper.intersection(box(x0 - 1e-9, -1, x0 + 1e-9, 2)).bounds[1::2]
    shift = gam * x0 + c
    body += f"  \\draw[line width=1.8pt, piece1!75!black] ({x0 * S:.4f},{lo * S:.4f}) -- ({x0 * S:.4f},{hi * S:.4f});\n"
    body += f"  \\draw[line width=1.8pt, piece2!75!black] ({(x0 - delta) * S:.4f},{(lo + shift) * S:.4f}) -- ({(x0 - delta) * S:.4f},{(hi + shift) * S:.4f});\n"
    body += f"  \\node[right, font=\\small] at ({x0 * S:.4f},{(lo + hi) / 2 * S:.4f}) {{$\\ell(x)$}};\n"
    body += f"  \\node[left, font=\\small] at ({(x0 - delta) * S:.4f},{((lo + hi) / 2 + shift) * S:.4f}) {{$\\ell(x)$}};\n"
    body += f"  \\draw[|-|, black!60] ({(x0 - delta) * S:.4f},-0.3) -- node[below, font=\\small] {{$\\delta$}} ({x0 * S:.4f},-0.3);\n"
    body += f"  \\node[above, font=\\small] at ({1 / (1 + E) * S:.4f},{E / (1 + E) * S:.4f}) {{roof $\\min(Ex,1-x)$}};\n"
    write("fibers.tex", body)
    return 4 * (1 + 1 / E) * upper.area


def landscape():
    """Figure: the best of the three explicit lower bounds over all triangle shapes."""
    n = 900
    t = np.linspace(1e-4, 0.5, n)
    h = np.linspace(1e-4, sqrt(3) / 2, n)
    T, Hh = np.meshgrid(t, h)
    valid = (1 - T) ** 2 + Hh**2 <= 1
    P, G, R = scores(T, Hh)
    M = np.maximum(np.maximum(P, G), R)
    best = np.argmax(np.stack([P, G, R]), axis=0).astype(float)
    M = np.where(valid, M, np.nan)
    best = np.where(valid, best, np.nan)
    assert np.nanmin(M) > K

    plt.rcParams.update({"font.family": "serif", "mathtext.fontset": "cm", "font.size": 9,
                         "axes.linewidth": 0.6, "xtick.major.width": 0.6, "ytick.major.width": 0.6})
    fig, axes = plt.subplots(1, 2, figsize=(6.3, 2.75), sharey=True, constrained_layout=True)
    ext = [t[0], t[-1], h[0], h[-1]]
    blues = plt.get_cmap("Blues")
    im = axes[0].imshow(M, origin="lower", extent=ext, aspect="auto", cmap=blues, vmin=K, vmax=1)
    cs = axes[0].contour(T, Hh, M, levels=[0.96, 0.97, 0.98, 0.99], colors="#333333", linewidths=0.5)
    axes[0].clabel(cs, fmt="%.2f", fontsize=7)
    cb = fig.colorbar(im, ax=axes[0], shrink=0.9, pad=0.02)
    cb.set_label("coverage", fontsize=8)
    cb.ax.tick_params(labelsize=7)
    cats = ListedColormap(["#257de0", "#f47230", "#00b894"])
    axes[1].imshow(best, origin="lower", extent=ext, aspect="auto", cmap=cats, vmin=-0.5, vmax=2.5, alpha=0.85)
    for i, lab in enumerate(["reflection", "glide", "rotation"]):
        region = best == i
        x, y = float(np.median(T[region])), float(np.median(Hh[region]))
        if lab == "reflection":  # a thin sliver: label it just above, with a leader
            axes[1].annotate(lab, xy=(x, y), xytext=(x - 0.07, y + 0.17), fontsize=8, color="#191919",
                             bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.85),
                             arrowprops=dict(arrowstyle="-", lw=0.5, color="#333333"))
        else:
            axes[1].text(x, y, lab, fontsize=8, color="#191919", ha="center", va="center",
                         bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.85))
    for ax in axes:
        ax.plot([1 - D_STAR], [0.004], marker="*", ms=9, color="#191919", mec="white", mew=0.6, clip_on=False)
        tt = np.linspace(0, 0.5, 200)
        ax.plot(tt, np.sqrt(1 - (1 - tt) ** 2), color="#191919", lw=0.6)
        ax.set_xlim(0, 0.5)
        ax.set_ylim(0, sqrt(3) / 2)
        ax.set_xlabel("apex abscissa $t$")
    axes[0].set_ylabel("apex height $h$")
    axes[0].set_title("Best of the three lower bounds", fontsize=9)
    axes[1].set_title("Family attaining it", fontsize=9)
    axes[0].text(1 - D_STAR - 0.012, 0.035, "infimum $K$", fontsize=8, ha="right", va="bottom", color="#191919",
                 bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.85))
    fig.savefig(OUT / "landscape.pdf")
    # where each family is best, for the text
    return {name: float(np.nanmean(best == i)) for i, name in enumerate(["reflection", "glide", "rotation"])}


if __name__ == "__main__":
    print("example coverages (reflection, glide, rotation):", example_packings())
    reflection_figure()
    print("glide figure coverage:", glide_figure())
    print("rotation figure coverage:", rotation_figure())
    print("thin figure coverage:", thin_figure(), "K =", K)
    print("fiber schematic coverage:", fiber_figure())
    print("share of shape space by best family:", landscape())
