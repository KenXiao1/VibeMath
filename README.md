# VibeMath

## Two congruent convex pieces in a triangle

[Read the proposed solution](research/mo352563/proof.md) · [Check the computations and research status](research/mo352563/verification.md) · [Original question](https://mathoverflow.net/questions/352563)

For every nondegenerate triangle the construction gives an optimal pair. The
proposed sharp infimum of the optimal coverage is $(18-8\sqrt2)/7$, about
**95.51845%**. No nondegenerate triangle attains it. Put the longest side
between $(0,0)$ and $(1,0)$ and reflect so the apex $(t,h)$ has $t\le1/2$ and
$h>0$. Optimal coverage approaches the infimum exactly when the apex approaches
$(1-1/(2\sqrt2-1),0)$. Section 4.4 bounds the gap above and below by constant
multiples of the horizontal distance to this point plus $h^2$.

For the example in Nandakumar's paper, the angle-bisector glide covers exactly
$4/(3+\sqrt{7853/6253})$ of the triangle. The [exact certificate](research/mo352563/paper_exact.py)
checks the matching upper bound over all directions.

![Three packings of the example triangle, with uncovered parts in gold](research/mo352563/example.png)

To get a certified bracket and the coordinates of a feasible pair for a unit base
and apex $(0.42,0.67)$, run

```sh
uv run --locked python research/mo352563/solver.py .42 .67 --gap 1e-8 --vertices
```

The general solver uses rational subdivision for the two direction parameters.
The proof describes a finite exact selection algorithm. The Lean files check
several parts of the argument. A complete Lean disproof has not been submitted.
