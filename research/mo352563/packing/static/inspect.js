import { $, all, letters, fmt, pct, esc, xyz, names } from "./common.js"
import { miniature } from "./plot.js"

const math = (t) => `<span class="math">${t}</span>`
const code = (t) => `<div class="formula">${esc(t)}</div>`
const table = (heads, rows, good = () => false) =>
  `<div class="scroll"><table><thead><tr>${heads.map((h) => `<th>${h}</th>`).join("")}</tr></thead><tbody>${rows.map((row, i) => `<tr class="${good(i) ? "good" : ""}">${row.map((cell) => `<td>${cell}</td>`).join("")}</tr>`).join("")}</tbody></table></div>`
const statement =
  "Lean proves the mathematical construction separately. It does not check this program or this individual result."
const supports = ["1", "2", "3", "1, 2", "1, 3", "2, 3", "1, 2, 3"]
let current,
  tab = "geometry",
  selected = "G3",
  cell = 0
const symbols = {
  U: "U",
  V: "V",
  RT: "G₂ = RT",
  RV: "RV",
  G3: "G₃ = U + RV",
  W: "W = Σ wᵢGᵢ",
  triangle: "G₁ = T",
}
function number(x, exact) {
  return (
    fmt(x, 9) + (exact && exact !== String(x) ? `<small class="exactValue">${esc(exact)}</small>` : "")
  )
}
function frame(r) {
  const [i, j, sign, delta] = r.chart,
    g = r.geometry
  return `<div class="props">
    <span>Unit frame <b>${r.order.map((i) => letters[i]).join(" → ")}</b></span>
    <span>Anchors <b>${letters[r.order[i]]}, ${letters[r.order[j]]}</b></span>
    <span>σ <b>${sign}</b></span><span>δ <b>${delta}</b></span>
    <span>s <b>${fmt(g.s, 8)}</b></span><span>q <b>${fmt(g.q, 8)}</b></span>
    <span>${delta < 0 ? "Orientation reversing" : "Orientation preserving"}</span></div>`
}
function construction(r) {
  const g = r.geometry,
    e = r.exact
  const minis = Object.keys(symbols)
    .map(
      (
        k,
        i,
      ) => `<button class="mini ${selected === k ? "selected" : ""}" data-poly="${k}" aria-pressed="${selected === k}">
    <svg viewBox="0 0 150 88" aria-hidden="true">${miniature([g[k]], 150, 88, [["#5276ee", "#0aa995", "#8d77d3", "#11a98f", "#4262dc", "#315bea", "#8192ae"][i]])}</svg>
    ${math(symbols[k])}</button>`,
    )
    .join("")
  const rows = g[selected].map(([x, y], i) => [
    i + 1,
    number(x, e?.[selected][i][0]),
    number(y, e?.[selected][i][1]),
  ])
  return (
    frame(r) +
    `<div class="construction">${minis}</div>
    <div class="infoGrid"><div>
    <h3>${math(symbols[selected])} · ${rows.length} vertices</h3>
    ${table(["#", "x", "y"], rows)}
    </div><div><h3>From the sum to the pieces</h3>
    <p>The longest side becomes the unit base. The third vertex is (${xyz(g.triangle[2])}). Each thumbnail fits its own bounds. Nearby vertices can coincide at display precision. Click a polygon to inspect its coordinates.</p>
    ${code("w = (" + xyz(g.weights) + ")\nP = (|T| / |W|) W")}
    <p>Scale W by ${fmt(g.coverage / 2, 9)}, apply Q = Rᵀ to the second copy and translate the copies to their anchors.</p>
    <h3>Separating line in the unit frame</h3>
    ${code(`${fmt(g.normal[0])} x ${g.normal[1] < 0 ? "−" : "+"} ${fmt(Math.abs(g.normal[1]))} y = ${fmt(g.level - g.offset, 9)}`)}
    <p>The anchored supports set the line level. The reference point z = (${xyz(g.z)}) determines only its direction.</p></div></div>
    <details><summary>Piece coordinates in the original frame</summary><div class="infoGrid">${g.pieces
      .map(
        (ps, k) =>
          `<div>${table(
            ["Piece " + (k + 1), "x", "y"],
            ps.map(([x, y], i) => [i + 1, number(x, e?.pieces[k][i][0]), number(y, e?.pieces[k][i][1])]),
          )}</div>`,
      )
      .join("")}</div></details>`
  )
}
function matrix(r) {
  const g = r.geometry
  return (
    frame(r) +
    `<div class="infoGrid"><div><h3>Mixed-area matrix</h3>
    <p>Each entry Dᵢⱼ is twice the mixed area M(Gᵢ,Gⱼ) in the unit frame.</p>
    ${table(
      ["D", "G₁", "G₂", "G₃"],
      g.D.map((row, i) => ["G" + "₁₂₃"[i], ...row.map((x, j) => number(x, r.exact?.D[i][j]))]),
    )}
    <h3 style="margin-top:16px">Orthogonal map R = Qᵀ</h3>${code(g.R.map((row) => "[" + xyz(row) + "]").join("\n"))}
    <p>R = σ [[1−q², −2δq], [2q, δ(1−q²)]] / (1+q²).</p>
    </div><div><h3>Optimal weights at these directions</h3>
    <p>For each row, v − (Dw)ᵢ must be nonnegative. A positive weight requires zero slack.</p>
    ${table(
      ["Generator", "Weight", "Slack"],
      g.weights.map((x, i) => [
        "G" + "₁₂₃"[i],
        number(x, r.exact?.weights[i]),
        number(g.slack[i], r.exact?.slack[i]),
      ]),
    )}
    ${code("v = wᵀDw = 2|W| = " + fmt(g.value, 10) + "\n2C / v = " + fmt(g.coverage, 10) + "    (C = 2|T|)")}
    <p>Supporting vertex indices, starting at 0, for (T, RT), (T, RV), (RT, U) and (U, RV) in inherited cyclic order.</p>
    ${code([0, 3, 6, 9].map((j) => "[" + r.contacts.slice(j, j + 3).join(", ") + "]").join("  "))}</div></div>`
  )
}
function faces(r) {
  const g = r.geometry
  return `<h3>Quadratic maximization on the simplex</h3>
    <p>On each support I, solve D[I, I] w[I] = c 𝟙 with Σwᵢ = 1. Discard negative weights. A singular stationary face has a constant-value direction reaching a smaller face. All ties are retained.</p>
    ${table(
      ["Support I", "Bordered determinant", "(w₁, w₂, w₃)", "Stationary value", "Status"],
      g.faces.map((f, i) => [
        "{" + supports[i] + "}",
        fmt(f.determinant, 9),
        f.weights ? xyz(f.weights) : "—",
        fmt(f.value, 9),
        {
          retained: "Retained",
          outside: "Negative weight",
          singular: "Singular · reduce",
          maximum: "Maximum",
        }[r.faceStates[i]],
      ]),
      (i) => r.faceStates[i] === "maximum",
    )}
    <p>Values are rounded for reading. ${r.exact ? "The JSON export preserves exact entries." : "The maximizing weight is for the selected sample."}</p>`
}
function contactPlot(r, c) {
  const map = r.contactMaps?.find((m) => String(m.chart) === String(c.chart))
  if (!map) return ""
  const { size, runs, bounds } = map,
    [a, b, d, e] = bounds
  const w = 306,
    h = 164
  const selected = cell + 1
  const strips = runs
    .map(
      ([i, row, x, x2]) =>
        `<rect data-contact="${i - 1}" x="${(x * w) / size}" y="${(h * (size - row - 1)) / size}" width="${(w * (x2 - x)) / size + 0.1}" height="${h / size + 0.1}" fill="${i === selected ? "#547af0" : ["#d6e5f9", "#c8ede5", "#f9e2c0", "#dad5f4"][i % 4]}"/>`,
    )
    .join("")
  const g = r.geometry
  const marker =
    String(r.chart) === String(c.chart) && a < b && d < e
      ? `<g transform="translate(${(w * (g.s - a)) / (b - a)} ${(h * (e - g.q)) / (e - d)})" pointer-events="none"><circle r="6" fill="#11273f" stroke="white" stroke-width="2"/></g>`
      : ""
  return `<svg class="contacts" viewBox="0 0 425 213" aria-label="Sampled s and q chart. The selected contact region is blue.">
    <g transform="translate(88 14)">
      <g shape-rendering="crispEdges">${strips}</g>
      <rect width="${w}" height="${h}" fill="none" stroke="#9daabc" pointer-events="none"/>
      ${marker}
      <g fill="#576781" font-size="11"><text x="-7" y="4" text-anchor="end">${fmt(e, 8)}</text><text x="-7" y="${h}" text-anchor="end">${fmt(d, 8)}</text>
      <text y="${h + 20}">${fmt(a, 8)}</text><text x="${w}" y="${h + 20}" text-anchor="end">${fmt(b, 8)}</text>
      <text x="-18" y="${h / 2}" class="math">q</text><text x="${w / 2}" y="${h + 21}" class="math">s</text></g>
    </g></svg>
    <p>${size} × ${size} ${map.proxy ? "rational proxy " : ""}samples. Click a region to select it. Blue marks the selection, the dot marks the chosen lift on its chart. A grid can miss ties and isolated points.</p>`
}

function formula(source) {
  // Render chained WL inequalities as comparisons. Keep the original in JSON.
  let s = source
  const re = /Inequality\[([^\[\]]*(?:\[[^\[\]]*\][^\[\]]*)*)\]/g
  s = s.replace(re, (orig, body) => {
    if (body.includes("Root[")) return orig
    return body
      .replaceAll(", LessEqual, ", " ≤ ")
      .replaceAll(", GreaterEqual, ", " ≥ ")
      .replaceAll(", Less, ", " < ")
      .replaceAll(", Greater, ", " > ")
  })
  return code(s.replaceAll(" && ", "  ∧  ").replaceAll(" || ", "\n∨  ").replaceAll(" == ", " = "))
}
function cells(r) {
  const cad = r.cad
  if (!cad)
    return "<h3>No CAD projection for this run</h3><p>Run Exact CAD to inspect the projected value intervals, contact conditions and a lift at the minimum. Rational subdivision boxes belong to the interval certificate.</p>"
  const c = cad.cells[cell]
  return `<div class="actions runrow"><label for="cellPick">Support region</label><select id="cellPick">
    ${cad.cells.map((c, i) => `<option value="${i}" ${i === cell ? "selected" : ""}>${i + 1} / ${cad.cells.length} · ${cad.winningCells.includes(i + 1) ? "At minimum" : c.feasible ? "Feasible" : "Excluded"}</option>`).join("")}</select></div>
    <div class="infoGrid"><div><h3>Contact domain · (s, q)</h3>
    <p>Chart (i, j, σ, δ) = (${c.chart.join(", ")}). ${c.dominantFace.length ? "A first-variation sign check proves dominance of face {" + c.dominantFace.join(", ") + "}." : "All seven stationary systems were considered."}</p>
    ${contactPlot(r, c)}${formula(c.domain)}<p>Contacts in cyclic order</p>${code(c.contacts.join(", "))}
    <h3>Value cells for this region</h3>${formula(c.projection)}
    </div><div><h3>Union projected onto v</h3>
    <p>Each formula can describe several CAD cells. Weak inequalities preserve equality boundaries, where multiple regions can agree. Values above the feasible cap are omitted.</p>
    ${formula(cad.projection)}<h3>First feasible value</h3>${code(cad.minimum)}
    <h3>Lift in region ${cad.selectedCell}</h3>${formula(cad.lift)}
    <p>Region numbers at the minimum · ${cad.winningCells.join(", ")}</p></div></div>`
}
function proof(r) {
  if (!r.certificate)
    return `<h3>Numerical evidence only</h3><p>${r.strategy ? "This is a fixed-direction construction." : "The fast search uses sampled directions, numerical refinement and explicit constructions."} The displayed pair was reconstructed and checked at its selected directions. No certified upper bound or exact global optimum is claimed.</p><p>${statement}</p>`
  const cover = r.certificate.cover
  let left, right
  if (r.mode === "interval") {
    left = `<h3>Certified coverage interval</h3>${code("[" + r.outwardPercent.join("% , ") + "%]")}
      <p>Percentages rounded outwards. The lower endpoint uses an exactly checked rational packing. The upper endpoint covers all separator and motion directions.</p>
      <p>${cover.boxes} boxes · requested absolute gap ${cover.tolerance} · ${cover.met ? "target met" : "stopped at " + cover.stop}</p>`
    right = `<h3>Exact fractions</h3>${code("Lower = " + cover.lower + "\nUpper = " + cover.upper + "\nWidth = " + cover.gap)}`
  } else {
    const c = r.cad,
      root = r.roots.coverage
    left = `<h3>CAS-verified global optimum</h3>${code("F(T) = " + r.exact.coverage)}
      <p>${esc(c.method)}. ${cover.epsilon !== "0" ? "The initial cover uses a rational proxy with a checked error bound. Elimination uses the original algebraic input." : ""} ${c.method.startsWith("Area") ? "A symmetric cut attains the universal coverage cap." : `A rational cover of ${cover.boxes} boxes leaves ${cover.regions.length} chart region(s) for exact elimination.`}</p>
      <p>Wolfram Kernel ${esc(c.kernel)}. The exact lift passed checks of the seven face systems, orthogonality, containment, separation, congruence and area.</p>
      <h3>Comparison with known packings</h3>
      ${table(
        ["Construction", "Coverage ≈", "Exact comparison"],
        Object.entries(r.strategySigns).map(([key, sign]) => [
          names[key],
          pct(r.strategies[key], 8),
          sign === 0 ? "Attains optimum" : "Strictly lower",
        ]),
        (i) => Object.values(r.strategySigns)[i] === 0,
      )}
      <p>The comparisons use algebraic signs. The kernel also verified F(T) &gt; (18 − 8√2) / 7.</p>`
    right = `<h3>Coverage root</h3><p>Minimal polynomial coefficients in ascending order, followed by an isolating interval. A rational root has equal endpoints.</p>
      ${code("[" + root.coefficients.join(", ") + "]\n[" + root.isolation.join(", ") + "]")}
      <h3>Algebraic directions</h3>${code("s = " + r.exact.s + "\nq = " + r.exact.q)}`
  }
  return `<div class="infoGrid"><div>${left}</div><div>${right}</div></div>
    <h3>Reproduce the calculation</h3><p>Export the solution JSON and run this from the repository root. ${r.cad ? "A local Wolfram kernel is required for replay." : ""}</p>
    ${code("uv run --locked python main.py verify vibemath-" + r.mode + ".json")}<p>${statement}</p>`
}
function render() {
  const body = $("details")
  if (!current) {
    body.textContent = "Run the solver to inspect a construction."
    return
  }
  body.innerHTML = { geometry: construction, matrix, faces, cells, proof }[tab](current)
  all("[data-poly]").forEach(
    (btn) =>
      (btn.onclick = () => {
        selected = btn.dataset.poly
        render()
      }),
  )
  if ($("cellPick"))
    $("cellPick").onchange = (e) => {
      cell = +e.target.value
      render()
    }
  const map = body.querySelector(".contacts")
  if (map)
    map.onclick = (e) => {
      if (e.target.dataset.contact != null) {
        cell = +e.target.dataset.contact
        render()
      }
    }
}
export function inspect(result) {
  current = result
  cell = result?.cad?.selectedCell - 1 || 0
  render()
}
export function openTab(key) {
  tab = key
  all("[data-tab]").forEach((btn) => btn.classList.toggle("active", btn.dataset.tab === key))
  render()
}
all("[data-tab]").forEach((btn) => (btn.onclick = () => openTab(btn.dataset.tab)))
