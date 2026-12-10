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
| Google Scholar | Both a title query and a broader phrase query returned HTTP 403. I could not verify its results directly. |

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
The three-family crossover is near $(.451087,.522690)$, close to the reported
$(.45,.53)$. **I could not reproduce the reported 0.942 tie.** At the printed
point the bisectors alone give 0.94310295, and the reconstructed rotation gives
0.95080347. The abstract's 5.6% waste and the body's 0.942 coverage also differ
by 0.2 percentage points after taking complements. Rounding, lattice choice, and
the missing implementation prevent attributing this difference to one cause.
The certificate for unrestricted packings is a separate calculation.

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
```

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
* The Wolfram script checks 16 algebraic identities and inequalities, including
  every slope regime for both orientations of the thin limit.
* [Lower.lean](../../VibeMath/Lower.lean) proves the strict scalar comparison for
  the three families. [Reflection.lean](../../VibeMath/Reflection.lean) verifies
  the integrated reflected-overlap bound and the exact quadratic gap identity.
  [Fibers.lean](../../VibeMath/Fibers.lean) proves the integrated bound for any
  interval-integrable profile dominated by the five affine functions.
  [Upper.lean](../../VibeMath/Upper.lean) checks the slope inequalities and the
  logical contradiction **conditional on** strict lower and arbitrarily close
  upper bounds. The audit reports only `propext`, `Classical.choice`, and
  `Quot.sound` for the four checked theorems.
* **Formalization remains incomplete.** A Lean disproof still has to connect the
  planar sets and Lebesgue areas in the actual statement to the construction
  scores and fiber bounds, including the normalization and the passage to a thin
  triangle or its finite-height estimate. The mixed-area algorithm is also a
  mathematical proof. No claim of kernel verification of the entire result is made.
