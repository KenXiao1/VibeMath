# VibeMath triangle packing

The application computes two congruent convex polygons with disjoint interiors inside a triangle. It allows orientation-reversing motions. The solver, command-line interface, local server and browser view share the same input and output format.

[Mathematical derivation and checks](mathematics.md) · [Proof](../proof.md) · [Paper source](../paper/paper.tex) · [Lean verification record](../verification.md)

## Launch

From the VibeMath repository root, with [uv](https://docs.astral.sh/uv/) installed, run

```sh
uv sync --locked
uv run --locked python main.py
```

Open [http://127.0.0.1:8765/](http://127.0.0.1:8765/). Use `Ctrl+C` in the terminal to stop. To change ports, run `uv run --locked python main.py serve --port 8899`. The server binds only to IPv4 loopback. It serves the UI and bundled research files locally. There is no frontend build, CDN or cloud compute dependency.

Python 3.12 or later and the locked packages suffice for Fast, Interval and the shape explorer. Exact CAD and exact replay additionally require an activated local Wolfram kernel. The bridge checks `VIBEMATH_KERNEL`, `WolframKernel`, the executable search path, standard macOS application locations and finally `wolframscript`. On a nonstandard installation set the path to the kernel executable before launching. For example, on macOS with Wolfram installed in Applications, use

```sh
export VIBEMATH_KERNEL="/Applications/Wolfram.app/Contents/MacOS/WolframKernel"
uv run --locked python main.py
```

The program starts a fresh kernel process for each elimination. A discovered executable still needs an active license. No Wolfram Cloud account, notebook session or access token is used.

## First run

1. Drag the white vertex handles or edit A, B and C. Focus a handle and use the arrow keys to nudge it. Shift increases the step. Drag empty space to pan, use the zoom buttons and click **Fit to view** to recenter. Toggle individual layers in the legend. On thin triangles, **Stretch short axis** is an explicitly distorted view and disables vertex dragging until true scale is restored.
2. Select **Interval**, choose a target absolute coverage gap and box budget, then click **Run solver**. Inspect the exact fractions in **Certificate**. The drawing always uses the feasible lower witness.
3. Select **Exact CAD** and run the Nandakumar example. Open **CAD cells** to inspect the projected value sets and the lift at the minimum. Turn on **Test all face bounds** to disable the certified dominant-face shortcut. The solver still simplifies inequalities with signs proved on the whole box.
4. Try **Tilted reflection**. For this input the optimal coverage exceeds all four named constructions. Use **Mixed area** and **Seven faces** to inspect the stationary systems, negative weights, singular reductions and tied maxima. The construction thumbnails have independent scales.
5. In **Shape space**, click on a valid heatmap cell or move with the arrow keys. Choose a strategy to preview it. **Open in construction** opens that numerical direction or the refined Fast search. Use **Gain over four constructions** and **Locate largest sampled gain** to find an improvement on the selected grid. **Zoom near t₀** recomputes the grid over $0.4<t<0.5$ and $0<h<0.175$ with five times the linear sampling density.
6. Run a positive-height sweep with **Numerical**, **Certified interval** or **Exact CAD**. Select any completed height to inspect its construction. The two certified modes reopen the saved result with its original evidence, without a second solve.

### Evidence and limits

| Mode | What is computed | What is certified |
| --- | --- | --- |
| Fast | Floating-point chart search with explicit starts and local refinement. Drag previews use fewer directions. | The selected pair is reconstructed and checked at rational directions. No upper bound or global optimality claim. |
| Interval | Rational branch and bound starting from 24 rectangles covering all 12 charts. | An exact feasible lower witness and a rational upper bound on the global optimum. A time or box limit can leave a wider valid interval. |
| Exact CAD | Rational pruning followed by exact projection, lifting, reconstruction and identity checks with Mathematica. | A CAS-verified optimum for the input. On symmetric triangles a singleton lift attains the area cap. A timeout, unavailable kernel, memory limit or failed check produces no exact answer. |

The percentages in the interval banner are rounded outwards by integer arithmetic. The top statistics, drawings, CSV files, heatmaps, previews and smooth comparison values are rounded. The heatmap's direction search uses a coarser grid than a full Fast solve. Its colors carry no certificate. The star denotes the excluded zero-height limit. In Numerical and Interval, the `t₀` sweep uses the displayed 30-place rational approximation. In Exact CAD it uses the algebraic abscissa `1-(1+2*sqrt(2))/7` itself. A point from the grid is represented by its rational cell center. A point carried over from an arbitrary construction uses the normalized display coordinates for numerical exploration.

The [Lean development](../../../VibeMath/Solution.lean) establishes the mathematical results separately. The browser does not run Lean. No exported computation is a Lean proof.

### Inputs

Enter coordinates as integers, finite decimals, fractions, scientific notation or arithmetic with `+ - * /` and parentheses. Decimal text is rationalized exactly. Exact CAD also accepts `sqrt(x)` and `root(k,c0,...,cn)`. The latter selects the kth **distinct real** root in increasing order, starting at 1, of the polynomial with integer coefficients in ascending powers. For instance, `root(2,-3,0,4)` denotes `sqrt(3)/2`. The parser accepts a limited arithmetic syntax and never evaluates source code.

Any vertex order, translation, scale and orientation are allowed. Zero-area and repeated-vertex triangles are rejected. The solver normalizes by the longest side and maps the output back into the given coordinates. A coordinate expression is limited to 160 ASCII characters, 64 syntax nodes and decimal exponents from −100 to 100. Large or extreme-scale cases can exceed the range of the drawing. When subtraction of rounded world coordinates would lose the altitude, the drawing and CSV use a labeled unit frame. Edit the original coordinates in the form. Exact vertex coordinates in JSON stay in the original frame. Fast refuses heights below `1e-14` times the longest side. Use rational Interval or Exact CAD for very thin inputs.

The web time limit is 0.1–3600 seconds. The CLI allows 0.01–86400 seconds. The box budget is 24–200000, counting all nodes, including the initial 24. Interval checks the time between complete splits so an interruption never leaves a missing child. In Exact CAD, the budget limits only the rational pruning phase. Every surviving region goes to elimination. The kernel has a 1536 MiB computation memory limit. Algebraic coefficients, contact degeneracies and large denominators can make CAD expensive. Stop cancels the job. The kernel process group is terminated on cancellation or timeout on POSIX systems.

## Offline computation and replay

Use the CLI from the repository root without starting a web server.

```sh
uv run --locked python main.py solve --mode fast --vertices 0 0 10 0 4.2 6.7 -o sample.json
uv run --locked python main.py solve --mode interval --gap 1e-8 --budget 5000 -o bracket.json
uv run --locked python main.py verify bracket.json
uv run --locked python main.py solve --mode exact --seconds 60 -o optimum.json
uv run --locked python main.py verify optimum.json --seconds 300
uv run --locked python main.py solve --mode exact --vertices 0 0 1 0 1/3 'sqrt(2)/4' --all-faces -o radical.json
uv run --locked python main.py sweep --mode interval --t 9/20 --steps 5 -o brackets.json
uv run --locked python main.py sweep --mode exact --t limit --steps 7 --seconds 300 -o exact-heights.json
uv run --locked python main.py verify exact-heights.json --seconds 300
```

The sweep uses heights $10^{-1}$ through $10^{-n}$, with `--steps` between 2 and 8. Its time limit applies to the whole experiment. A limit or kernel failure after a completed height preserves the finished rows and marks the series as partial. The CLI then returns status 2. A failure before the first height produces no sweep. Replay of a partial series checks the completed rows and reports how many were verified.

Omitting `--vertices` selects the Nandakumar example. The CLI writes JSON to stdout unless an output path is provided. An error returns a nonzero exit code. To use the independent Python API, pass string coordinates to preserve the input text.

```python
from research.mo352563.packing.engine import solve, verify_export

triangle = [[0, 0], [1, 0], ["21/50", "67/100"]]
r = solve(triangle, mode="interval", gap="1e-8", budget=5000)
print(r["outwardPercent"], r["interval"]["met"])
print(verify_export(r))
```

### Export contents

- **SVG** saves the geometry and visible layers, including any stretch annotation. **CSV** saves approximate polygon and separator vertices in the original coordinate frame, except for the explicitly labeled unit-frame fallback.
- **Solution JSON** saves the input, evidence class, geometry, contacts, frame order and face states. In Interval the `exact` object is the rational lower witness. In Exact CAD it contains the algebraic optimum in Wolfram InputForm, with minimal polynomials and isolating intervals for coverage, the doubled sum area and both direction parameters in `roots`. `geometry` is for display. In CAD exports `strategySigns` records the exact sign of the optimum minus each named score. Zero denotes an attaining construction, and one denotes a strictly lower score.
- **Certificate** is part of the same JSON. Replay reconstructs the full subdivision and recomputes every terminal enclosure. For CAD it also checks the proxy, rebuilds surviving rectangles, reruns elimination with the original coordinates and compares the result and geometry. It can take as long as the original calculation. It depends on the mathematics of the bounds, FLINT and the local CAS. Equivalent expressions or different tied lifts from a different kernel version can fail the strict comparison. Timing, plot rasters and strategy estimates are outside the certificate.
- **Shape samples CSV** includes rational center coordinates and floating-point scores. The raw `gain` column is a fraction of triangle area. The UI multiplies it by 100 for percentage points. **Height experiment JSON** includes a complete report for every certified height. Replay it with the same `verify` command. Plotted gaps to the irrational constant are decimal approximations. The exact sweep calculates them from high-precision isolating intervals, avoiding cancellation near $K$.

## Reproduction tests

```sh
uv run --locked python -m pytest -q research/mo352563
```

The test suite includes the original geometry tests. Kernel tests automatically skip when no executable is found. Use `VIBEMATH_SKIP_KERNEL=1` to explicitly skip them on a machine with an unactivated installation. The Wolfram tests use real kernel invocations, including both epigraph paths, algebraic inputs, an isolated equality cell, singular systems, a seam, near-symmetry and a flat limit.

For optional end-to-end testing, leave the server running. In a second terminal at the repository root, install Playwright outside the checkout and run

```sh
npm install --prefix /tmp/vibemath-browser playwright@1.65.1
/tmp/vibemath-browser/node_modules/.bin/playwright install chromium webkit
export NODE_PATH=/tmp/vibemath-browser/node_modules
node research/mo352563/packing/tests/browser.cjs
WEBKIT=1 node research/mo352563/packing/tests/browser.cjs
```

The test uses `.venv/bin/python` for certificate replay. Override `PYTHON` or `VIBEMATH_PORT` as needed. Set `SKIP_CAD=1` to omit the live browser CAD steps.

## Code map

| Source | Responsibility |
| --- | --- |
| [Inputs](inputs.py), [geometry](geometry.py), [shared solver](../solver.py) | Exact normalization, supports, mixed area, face systems, anchoring and checks |
| [Numerical search](numerical.py), [exploration](explore.py) | Vectorized search, comparison constructions, maps and sweeps |
| [Bounds](bounds.py) | Rational search, box transcript, CAD pruning and replay |
| [Geometry.wl](Geometry.wl), [Elimination.wl](Elimination.wl) | Exact algebraic geometry, sign tests, projection and lift |
| [Engine](engine.py), [kernel bridge](exact.py), [kernel entry point](Run.wls) | Public API, verification, isolated kernel jobs |
| [Local server](web.py), [web UI](static/index.html) | Job handling, rendering and interaction |
