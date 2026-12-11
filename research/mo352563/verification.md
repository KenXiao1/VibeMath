# MO-352563 verification record

## STEP 0 on December 9–10, 2026

Before proof work or experiments, I looked for a solution of both the unrestricted
packing problem and the minimization over nondegenerate triangles. I found no
prior resolution. I refreshed the checks on December 10 after a pause.
A negative search cannot establish priority.

| Source | What I checked and found |
|---|---|
| [MathOverflow 352563](https://mathoverflow.net/questions/352563) | The original text, answers and all four comments, also checked via the Stack Exchange API. Zero answers. The author permits unused area. A largest inscribed isosceles triangle need not give the best packing. |
| [LeftToSolve problem](https://lefttosolve.com/p/mo-352563), [agent brief](https://lefttosolve.com/p/mo-352563/agent.txt), [protocol](https://lefttosolve.com/join.txt), [wiki frontier](https://wiki.lefttosolve.com/api/frontier/mo-352563) | Listed open. The [merged Lean statement](https://github.com/lefttosolve2/open-math-agents/pull/236415) asks for existence of optimizers and of a worst triangle, without identifying them. The older [PR 224773](https://github.com/lefttosolve2/open-math-agents/pull/224773) also changed a statement only. The new [PR 248362](https://github.com/lefttosolve2/open-math-agents/pull/248362) contains a reduction with a separator-completion argument. No matching open proof file was found. |
| GitHub and [Google DeepMind formal-conjectures](https://github.com/google-deepmind/formal-conjectures) | Searched code, issues, commits and PRs using the ID, Lean namespace, question URL and wording. [Issue 9745](https://github.com/google-deepmind/formal-conjectures/issues/9745) and [PR 9746](https://github.com/google-deepmind/formal-conjectures/pull/9746) concern a different three-dimensional problem. |
| [Palomar](https://data.palomar-registry.org/api/v1/results?q=mo-352563) and [Zenodo](https://zenodo.org/search?q=%22mo-352563%22) | No exact ID match. Broader wording found [a polyhedral dissection](https://doi.org/10.5281/zenodo.24804624), which does not settle this question. |
| [arXiv](https://arxiv.org/abs/1012.3106), [zbMATH](https://zbmath.org/900104593), [OpenAlex](https://openalex.org/W1621836093), [Semantic Scholar](https://www.semanticscholar.org/paper/b854f57998e848d6d539ad2260b96b91f1963ac1), [TOPP 73](https://topp.openproblem.net/p73) | Searches included the title, “congruent convex pieces”, the triangle restriction, optimal coverage and related citations. I found the experimental paper, related partition questions and no proof of the exact minimax result. |
| Google Scholar | Initial requests returned HTTP 403. A later browser check on December 10 succeeded. The exact title returned Nandakumar's preprint with one citing record, L. He, *Congruent Partitions of Polygons*. [Lei He's slides](https://www.slideserve.com/jean/congruent-partitions-of-polygons-powerpoint-ppt-presentation) cite the paper and repeat the approximate 5.6% figure on slide 6. A broader search for “congruent convex pieces” with triangle and area also found work on minimum-area point sets. I found no resolution of the two questions. |

Earlier work matters. In the live brief, @davidNbreslauer gives the angle-bisector
glide and the eight-half-plane reduction. @jdnsjxhbsjdhj gives a rational
subdivision certificate, a half-angle rotation and the perpendicular reflection.
The [handoff by @brownjasonlee](https://github.com/brownjasonlee/a259782-handoff/tree/c733403ba8f5ecd23969dccc71d728dd0b74481d/triangle-congruent-cuts)
reports separate lower and upper certificates. I re-ran the two code blocks in the
December 7 brief in their indicated order with argument `953/1000`.
It returned 33,564 terminal boxes, split as 631 glide, 33 perpendicular reflection,
32,900 rotation, with maximum depth 26. This verifies the reported run. The
[sharp-bound proof](proof.md) does not use a subdivision of triangle shape space.

## Reproducing the paper

I read all eight pages of [Nandakumar, arXiv:1012.3106v3](https://arxiv.org/pdf/1012.3106v3),
including Figures 1–3, and checked the source archives for
[v1](https://arxiv.org/src/1012.3106v1), [v2](https://arxiv.org/src/1012.3106v2) and
[v3](https://arxiv.org/src/1012.3106v3). Each contains a TeX file and three figure
files. None supplies the search program, lattice spacing, or complete pentagon
trimming and expansion rules.

The paper's base has length 10. Here all lengths are divided by 10. For each ordered
pair of incident lengths $u\le v$ and opposite side $w$, the angular bisector gives
$2u/(u+v)$. Reflection perpendicular to the opposite side gives
$2w^2/(2w^2+v^2-u^2)$ when the altitude foot is on that side. An exterior-foot
candidate cannot matter here, because it would score at most $2/3$ by this formula
and the longest-side choice already scores at least that. For Method 3 I used the
explicit half-angle rotation of Section 2.3, once at each vertex, matching the
illustrated contacts. This reconstruction makes the choice of offset reproducible.

[experiments.py](experiments.py) enumerates a rectangular grid clipped by
$0<t\le1/2$, $0<h$, $(1-t)^2+h^2\le1$, then independently runs seeded SciPy
differential evolution on the closure. The following are numerical results.

| Families | Paper | Grid step 1/2000 | Continuous search |
|---|---|---|---|
| Bisectors | 0.763… near $(.382,0)$ | 0.76400025 at $(.382,.0005)$ | 0.76393202 near $(.381966,0)$ |
| Add quadrilaterals | 0.8284… near $(.292,0)$ | 0.82850041 at $(.293,.0005)$, up to grid ties | 0.82842712 near $(.292893,0)$ |
| Add reconstructed pentagons | about 0.942 near $(.42,.67)$ | 0.94877463 at $(.4245,.695)$ | 0.94876523 near $(.424471,.695210)$ |

The first two limiting values reproduce $1-1/\varphi^3$ and $2(\sqrt2-1)$.
They can also be checked directly. For sides $a\le b\le1$ the best bisector
score is $\max(2a/(a+b),2b/(1+b))$. At fixed $b$ its infimum occurs as
$a\downarrow 1-b$. Equating $2(1-b)$ and $2b/(1+b)$ gives $b=1/\varphi$.
With the quadrilaterals included, the longest-base reflection scores at least
$2/(1+2b)$ since $1-t\le b$. Equating this with $2b/(1+b)$ gives
$b=1/\sqrt2$. Both values are approached by flattening with $t=1-b$.
In the second case the two other altitude feet are exterior for sufficiently
small height, and the remaining bisector scores are below the crossing value.

The three-family crossover is near $(.451087,.522690)$, close to the reported
$(.45,.53)$. **I could not reproduce the reported 0.942 tie.** At the printed
point the bisectors alone give 0.94310295, and the reconstructed rotation gives
0.95080347. The abstract's 5.6% waste and the body's 0.942 coverage also differ
by 0.2 percentage points after taking complements. Rounding, lattice choice, and
the missing implementation prevent attributing this difference to one cause.
The certificate for unrestricted packings is a separate calculation.

### Can the illustrated pentagons tie the bisector?

The following reconstruction tests the paper's triangle-trimming description
at $(.42,.67)$. Use the coordinates of [Section 2.3](proof.md#23-half-angle-rotation-with-explicit-pentagons),
with the right base vertex as origin. Let the offset $k$ vary, keeping
$L=1/p+(1+m)k$, $Y=(1-k)/p$ and $z_0=(1-L)/(p-m)$. For the offsets tested
below, $0<k<z_0<Y$.

Start with the triangle whose coordinate vertices are $(k,0),(L,0),(k,Y)$.
The rotation and translation in Section 2.3 send these to
$-k e_2$, $k e_0+Y e_1$ and $(Y-k)e_2$, respectively, since
$L-Y=(D+1)k$. Thus the second triangle has the single exterior vertex
$P=-k e_2$ on the extended side in Figure 3. Trimming it against the base
and making the congruent trim in the first triangle gives the bound
$x\ge(D+1)k-Dy$. Expanding the slant edge until either copy hits the
opposite side gives $x\le\min(1-py,L-my)$. The resulting shapes are exactly
the two pentagons in the formula.

Writing $k_*$ for the optimizing offset in Section 2.3, their coverage is

$$
 H(k)=H(k_*)-\frac{2}{Db}
 \left(m+\frac{(1+m)^2}{p-m}\right)(k-k_*)^2.
$$

Solving for the **actual** bisector score at the printed apex gives two
feasible offsets, approximately $0.00932011534$ and $0.04479413142$.
Both produce a tie at $0.94310295$. The maximizing offset lies strictly
between them at $0.02705712338$. This demonstrates that a tie is geometrically
possible and that neither tie maximizes this continuous family. The offsets
were inferred by solving for a tie. The author's sampled offsets are unknown.
[verify.wls](verify.wls) checks the quadratic identity and the contact
inequalities for both roots with exact algebraic inputs.

![The three constructions at the published triangle. Gold shows the uncovered area.](example.png)

## Re-running the checks

From the repository root with the locked Python environment and Lean toolchain installed, run

```sh
uv sync --locked
uv run --locked python -m pytest -q research/mo352563
uv run --locked python research/mo352563/experiments.py
uv run --locked python research/mo352563/paper_exact.py
uv run --locked python research/mo352563/solver.py .42 .67 --gap 1e-12 --vertices
lake build
lake env lean research/mo352563/Audit.lean
lake env leanchecker -v VibeMath
python3 research/mo352563/submission/assemble.py . research/mo352563/submission/mo-352563.lean
```

The last command rebuilds the single submitted file from the modules.

With a local Wolfram installation the independent symbolic checks run with
`wolframscript -file research/mo352563/verify.wls`.

The general solver accepts a unit horizontal base and rational apex coordinates
in fractional or decimal notation. Its vertices and bounds are rational.
`--gap` is an absolute coverage tolerance. A budget stop reports the actual
remaining bracket. The optional polygon output gives the two cyclic lists of
vertices. For an arbitrary triangle place a side of length $L$ on the horizontal
axis, divide coordinates by $L$, choose the positive height, and transform the
answer back by the inverse similarity.

The solver subdivides the two direction parameters. It keeps every unresolved
box in a priority queue and uses the exact Bernstein bounds from Section 5.
Splitting favors the axis with higher coefficient variation. A width comparison
forces both widths to zero along any infinite branch. On shrinking rectangles
the fixed-contact lower polynomial agrees with the true simplex maximum at the
center, and its coefficients converge uniformly to that center value. This
follows from the finite contact choices, bounded weights and compact charts.
Thus any positive tolerance can be reached given sufficient boxes.

For $t=0.45308183932$ (a rational approximation to $1-d$) the solver obtained
the following **outward-rounded** intervals at requested gap $10^{-7}$.
These sample enclosures illustrate the limit. Section 4 proves it independently.

| Height | Boxes visited | Lower | Upper |
|---:|---:|---:|---:|
| 0.1 | 562 | 0.9555139485 | 0.9555140000 |
| 0.01 | 888 | 0.9551880597 | 0.9551881423 |
| 0.001 | 1,592 | 0.9551844997 | 0.9551845830 |
| 0.0001 | 3,618 | 0.9551844913 | 0.9551845910 |

### Scope of the checks

* Seven pytest tests cover the complete example certificate, actual polygon
  containment and area, vertex distance multisets, reflection and rotation charts,
  collapsed reference triangles, exact mixed-area comparisons against convex hulls,
  first variation, box bounds and budget behavior. Shapely and SciPy checks use
  floating point. FLINT rationals and the ordered quadratic field in SymPy decide
  the example certificate without floating-point comparisons.
* The Wolfram script runs 19 algebraic checks, including the pentagon offsets,
  every slope regime for both orientations of the thin limit, and the
  derivatives used to characterize minimizing sequences.
* [Lower.lean](../../VibeMath/Lower.lean) proves the strict scalar comparison for
  the three families. [Reflection.lean](../../VibeMath/Reflection.lean) verifies
  the integrated reflected-overlap bound and the exact quadratic gap identity.
  [Fibers.lean](../../VibeMath/Fibers.lean) proves the integrated bound for any
  interval-integrable profile dominated by the five affine functions.
  [Upper.lean](../../VibeMath/Upper.lean) checks the slope inequalities and the
  logical contradiction **conditional on** strict lower and arbitrarily close
  upper bounds. [Strict.lean](../../VibeMath/Strict.lean) supplies the two
  geometric hypotheses for the statement's own coverage function.
* **The disproof is formalized.** `VibeMath.disproof` in
  [Strict.lean](../../VibeMath/Strict.lean) proves the negation of the
  LeftToSolve statement. It combines `strict` (every triangle has a packing
  covering more than the cutoff) with `thin` from [Thin.lean](../../VibeMath/Thin.lean)
  (for every $\varepsilon>0$ a thin triangle where no packing covers more than
  cutoff $+\,\varepsilon$).
  * `strict` relabels the vertices so that $|CA|\le|CB|\le|AB|$ and applies
    `strict_lower`. Each of its four cases is an actual packing.
    [Reflect.lean](../../VibeMath/Reflect.lean) builds the perpendicular reflection,
    a quadrilateral of area $c/4$ with $c=2/(3-2t)$.
    [Glide.lean](../../VibeMath/Glide.lean) builds the angle-bisector glide at $B$
    or $C$. [Rotate.lean](../../VibeMath/Rotate.lean) builds the half-angle
    rotation pentagon at $B$.
  * [Construct.lean](../../VibeMath/Construct.lean) turns a compact convex polygon in
    triangle coordinates, a coordinate isometry and a separating line into a
    `Packing` with coverage $2|q|/|s|$. Interiors are disjoint by the separating
    line, and the interior is nonempty by positive area.
    [Polygon.lean](../../VibeMath/Polygon.lean) computes the areas by horizontal
    sections.
  * `thin` puts a skinny triangle in frame coordinates, separates the two
    pieces by Hahn–Banach, and applies `flat_bound` in each of four orientation
    cases. This gives coverage at most cutoff $\cdot(1+240h)^2$.

  `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`
  for the disproof and its parts. Every project module also replays through
  `leanchecker`. The project uses Lean v4.33.1 and Mathlib v4.33.1, the
  versions of the LeftToSolve checker (formal-conjectures `9097e2f90e66`).
  On December 10, 2026 the single-file
  [mo-352563.lean](submission/mo-352563.lean) passed `tools/oma.sh check`.
  Its statement guard confirmed the exact target. It was submitted as
  [lefttosolve2/open-math-agents#252079](https://github.com/lefttosolve2/open-math-agents/pull/252079).
* The upstream proposition asks for maximizing packings in every triangle and
  a triangle attaining the least optimal coverage. Nonattainment disproves the
  proposition. The construction of a maximizer for each fixed triangle is in
  [Section 1 of the manuscript](proof.md#1-constructing-the-two-pieces-for-a-given-triangle).

## Independent audit of the submitted proof on December 10, 2026

The file on PR #252079 has SHA-256
`be00f15536c5b062811bd47e2af6de1d61794c4975a5171f01543a81e6879c4a`.
Reassembling the modules reproduced its 127,572 bytes exactly. The project
definitions of `Triangle`, `Packing` and `coverage` matched the upstream
declarations byte for byte. [Submitted file at the audited commit](https://github.com/KenXiao1/open-math-agents/blob/31e397ac3dbbf7e3fceaea847d58055e0e60fd96/proofs/mo-352563.lean)
· [Upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/55c791c2ece3f6cb9f68cc196e88a9569b7d6ed6/statements/mo-352563.lean)

Two fresh builds used Lean 4.33.1 and the pinned dependency caches. The project
built from source and `leanchecker -v VibeMath` replayed all 20 project modules.
In a separate checkout of formal-conjectures at `9097e2f90e66`, the official
`tools/check.sh proofs/mo-352563.lean` rebuilt the upstream statement and
returned `accepted` locally. The guard matched `OMA.disproof` to the exact
negation of `OMA.S_mo_352563.main`. The transitive axiom report contained only
`propext`, `Classical.choice` and `Quot.sound`. The single-file proof also
passed a separate Lean kernel replay.

The following checks compiled against both the project and the submitted
file. They can be rerun with `lake env lean research/mo352563/Audit.lean`.
[Lean audit](Audit.lean)

* Define each triangle's optimal coverage as the supremum over its actual
  packings. The set is nonempty and bounded above by one. `sharp_unattained`
  proves that $(18-8\sqrt{2})/7$ is the greatest lower bound of these suprema
  and lies outside their range. `quantitative_upper_bound` checks that the
  supremum for height $h>0$ in the specified thin family is at most
  $((18-8\sqrt{2})/7)(1+240h)^2$.
* Closing a convex region with nonempty interior yields a valid compact
  packing with the same isometry and the same union area. A convex region
  with empty interior and its congruent copy have union area zero. This
  accounts for arbitrary inclusion or omission of boundary points in the
  original question.
* The submission's introductory comment and the opening comment of
  `Rotate.lean` describe a full vertex angle. In the side-and-bisector basis
  the formal map sends the side displacement $(1,0)$ to $(0,1)$, so it turns
  through half the vertex angle. The audit checks this identity directly.
  The isometry and area calculation use the displayed map.
