import { $, all, letters, api, job, fmt, pct, esc, icon, download, names, toast } from "./common.js"
import { Plot } from "./plot.js"
import { inspect, openTab } from "./inspect.js"
import { Explorer } from "./explorer.js"

const presets = {
  paper: [
    [0, 0],
    [10, 0],
    [4.2, 6.7],
  ],
  iso: [
    [0, 0],
    [10, 0],
    [5, 7.5],
  ],
  right: [
    [0, 0],
    [8, 0],
    [0, 6],
  ],
  rotation: [
    [0, 0],
    [10, 0],
    [4, 3],
  ],
  tilted: [
    [0, 0],
    [10, 0],
    [4.54, 0.4],
  ],
  thin: [
    [0, 0],
    [10, 0],
    [4.5308183932, 0.2],
  ],
}
const descriptions = {
  fast: "Numerically search all 12 direction charts. Updates automatically as you edit.",
  interval: "Bound the optimum by rational subdivision. The drawing shows the lower witness.",
  exact: "Use local Mathematica to eliminate direction parameters and recover an exact optimum.",
}
let dragFrame = 0
let mode = "fast",
  result = null,
  controller = null,
  schedule,
  activePage = "workspace",
  kernelReady = null
all("[data-icon]").forEach((el) => (el.innerHTML = icon(el.dataset.icon)))
const inputs = presets.paper.map((p, i) => {
  $("inputs").insertAdjacentHTML("beforeend", `<label for="p${i}x">${letters[i]}</label>`)
  return ["x", "y"].map((axis, j) => {
    const field = document.createElement("input")
    field.id = "p" + i + axis
    field.value = p[j]
    field.spellcheck = false
    field.autocomplete = "off"
    field.setAttribute("aria-label", letters[i] + " " + axis)
    field.addEventListener("input", () => changed(true))
    field.addEventListener("keydown", (e) => {
      if (e.key === "Enter") {
        e.preventDefault()
        run(true)
      }
    })
    $("inputs").append(field)
    return field
  })
})
const read = () => inputs.map((row) => row.map((el) => el.value.trim()))
const write = (points) => points.forEach((pt, i) => pt.forEach((v, j) => (inputs[i][j].value = v)))
const parse = (token) => {
  const parts = token.split("/")
  if (parts.some((v) => !v.trim()) || parts.length > 2) return NaN
  return Number(parts[0]) / (parts.length === 2 ? Number(parts[1]) : 1)
}
function msg(note = "", error = false) {
  $("message").textContent = note
  $("message").hidden = !note
  $("message").classList.toggle("error", error)
}
function clear() {
  result = null
  for (const key of ["coverage", "waste", "area"]) $(key).textContent = "—"
  $("elapsed").textContent = ""
  $("coverage").parentElement.querySelector("small").textContent = "Coverage"
  for (const key of ["coverage", "waste", "area"]) $(key).removeAttribute("title")
  $("evidence").textContent = "Unsolved"
  $("evidence").className = "badge waiting"
  $("outcome").hidden = true
  inspect(null)
}
function stop() {
  clearTimeout(schedule)
  cancelAnimationFrame(dragFrame)
  dragFrame = 0
  if (controller) controller.abort()
  controller = null
  busy(false)
}
function busy(isBusy) {
  for (const id of ["budget", "gap", "seconds", "literal"]) $(id).disabled = isBusy
  $("solve").classList.toggle("busy", isBusy)
  $("solve").querySelector("i").innerHTML = icon(isBusy ? "stop" : "play")
  $("solve").querySelector("span").textContent = isBusy ? "Stop calculation" : "Run solver"
}
function show(report, refit) {
  result = report
  const g = report.geometry,
    preview = report.preview
  const label = preview
    ? "Drag preview"
    : report.mode === "interval"
      ? "Certified interval"
      : report.mode === "exact"
        ? "CAS verified"
        : report.strategy
          ? "Fixed direction"
          : "Numerical"
  const val = (n) => `${(n * 100).toFixed(4)}<em>%</em>`
  // Subtraction from rounded coverage can erase a small, positive waste.
  const waste = g.wasteFraction
  const tiny = waste > 0 && waste < 0.0000005
  $("coverage").innerHTML = tiny ? "&gt;99.9999<em>%</em>" : val(g.coverage)
  $("coverage").title = tiny ? "Waste ≈ " + (waste * 100).toExponential(5) + "%" : pct(g.coverage, 12)
  $("waste").title = fmt(waste * 100, 10) + "%"
  $("area").title = "Triangle area " + fmt(g.area, 10) + " · wasted area " + fmt(g.wastedArea, 10)
  $("waste").innerHTML = tiny ? "&lt;0.0001<em>%</em>" : val(waste)
  $("area").innerHTML = fmt(g.pieceArea, 4) + "<em> u²</em>"
  $("coverage").parentElement.querySelector("small").textContent = report.interval
    ? "Witness coverage"
    : "Coverage"
  $("evidence").textContent = label
  $("evidence").className = "badge" + (report.mode !== "fast" ? " verified" : "")
  $("elapsed").textContent =
    report.seconds < 1 ? `${Math.round(report.seconds * 1000)} ms` : `${report.seconds.toFixed(2)} s`
  $("outcome").hidden = report.mode === "fast" && !report.strategy
  if (report.interval) {
    const b = report.interval
    $("outcome").innerHTML =
      `<strong>Certified interval</strong><code>[${report.outwardPercent.join("% , ")}%]</code>
      <span>${b.gap.toExponential(3)} gap · ${report.certificate.cover.boxes} boxes</span>
      <span class="${b.met ? "" : "error"}">${b.met ? "Target met" : b.stop === "timeout" ? "Timeout · gap remains" : "Box limit · gap remains"}</span>`
  } else if (report.cad) {
    $("outcome").innerHTML =
      `<strong>Exact optimum</strong><code>F(T) = ${esc(report.exact.coverage)}</code>
      <button id="inspectCells" class="plain right">Inspect CAD cells ↘</button>`
    $("inspectCells").onclick = () => {
      openTab("cells")
      $("details").scrollIntoView({ block: "nearest" })
    }
  } else if (report.strategy) {
    $("outcome").textContent =
      names[report.strategy] + " · fixed directions. Run the solver to search all directions."
  }
  plot.set(g.vertices, report, refit)
  if (!preview) inspect(report)
  if (report.interval && !report.interval.met)
    msg("The requested gap was not reached. The interval remains valid.", true)
  else if (plot.unit)
    msg("The drawing and CSV use the unit base to preserve detail. Edit the original coordinates above.")
  else msg()
}
function changed(refit = false, drag = false) {
  $("preset").value = "custom"
  if (drag && mode === "fast") {
    // At most one preview is requested per animation frame. Leave the previous
    // complete preview in place while the pointer's next sample is computed.
    if (!dragFrame)
      dragFrame = requestAnimationFrame(() => {
        if (!result?.preview) inspect(null)
        run(false, true)
      })
    return
  }
  stop()
  const vals = read().map((pt) => pt.map(parse))
  if (result || !drag) clear()
  if (vals.flat().every((x) => Number.isFinite(x) && Math.abs(x) < 1e251)) plot.set(vals, null, refit)
  else plot.set(plot.points, null, false)
  msg(mode === "fast" ? "" : "Input changed. Run the selected solver.")
  if (mode === "fast") schedule = setTimeout(() => run(refit), refit ? 230 : 0)
}
const plot = new Plot((i, p, drag) => {
  p.forEach((x, j) => (inputs[i][j].value = String(x)))
  changed(false, drag)
})
function progress(state) {
  const status = {
    queued: "Waiting for a solver slot…",
    starting: "Preparing triangle…",
    normalizing: "Checking algebraic coordinates…",
    pruning: `Bounding all charts · ${state.boxes || 0} boxes`,
    bounding: `Certifying · ${state.boxes} boxes · gap ≈ ${(state.upper - state.lower).toExponential(2)}`,
    launching: `Starting Mathematica · ${state.boxes} boxes checked`,
    lifting: "Lifting the minimum to exact directions…",
    checking: "Checking the exact polygons and mixed areas…",
    cad: `CAD · chart (${state.chart?.join(", ")}) · contact case ${state.case} of ${state.cases}`,
  }
  msg(status[state.stage || state.status] || "Computing…")
}
async function run(refit = false, preview = false, strategy = null) {
  stop()
  const vertices = read(),
    here = new AbortController()
  controller = here
  const payload = { vertices, mode, preview, strategy }
  if (mode !== "fast") {
    payload.seconds = Number($("seconds").value)
    if (mode === "interval")
      Object.assign(payload, { budget: Number($("budget").value), gap: $("gap").value })
    if (mode === "exact") payload.allFaces = $("literal").checked
    clear()
    plot.set(plot.points, null)
    busy(true)
    msg("Starting calculation…")
    $("evidence").textContent = "Calculating"
  }
  try {
    const report =
      mode === "fast"
        ? await api("solve", payload, here.signal)
        : await job(payload, here.signal, progress)
    if (controller === here) show(report, refit)
  } catch (e) {
    if (controller !== here || here.signal.aborted) return
    clear()
    plot.set(plot.points, null)
    $("evidence").textContent = "No result"
    msg(e.message, true)
  } finally {
    if (controller === here) {
      controller = null
      busy(false)
    }
  }
}
function selectMode(next, auto = true) {
  stop()
  mode = next
  all("[data-mode]").forEach((btn) => {
    const active = btn.dataset.mode === mode
    btn.classList.toggle("selected", active)
    btn.setAttribute("aria-pressed", active)
  })
  $("explain").textContent = descriptions[mode]
  $("options").hidden = mode === "fast"
  $("gapField").hidden = $("budgetField").hidden = mode !== "interval"
  $("literalField").hidden = mode !== "exact"
  clear()
  plot.set(plot.points, null)
  msg(
    mode === "exact" && kernelReady === false ? "No Wolfram kernel found. See launch instructions." : "",
    true,
  )
  if (auto && mode === "fast") run()
}
function load(points, name = "custom", strategy = null, certified = null) {
  stop()
  clear()
  write(points)
  $("preset").value = name
  plot.stretch = false
  const view = certified?.geometry.vertices ?? read().map((row) => row.map(parse))
  plot.set(view, null, true)
  msg()
  if (mode === "fast") run(true, false, strategy)
}
all("[data-mode]").forEach(
  (btn) =>
    (btn.onclick = () => {
      if (mode !== btn.dataset.mode) selectMode(btn.dataset.mode)
    }),
)
$("preset").onchange = (e) => load(presets[e.target.value], e.target.value)
$("reset").onclick = () => load(presets.paper, "paper")
for (const id of ["gap", "budget", "literal", "seconds"]) {
  $(id).addEventListener("input", () => {
    if (!result || mode === "fast") return
    clear()
    plot.set(plot.points, null)
    msg("Settings changed. Run the selected solver to update the result.")
  })
}
$("solve").onclick = () => {
  if (controller && mode !== "fast") {
    stop()
    clear()
    msg("Calculation stopped. No result was substituted.")
  } else run(true)
}
const explorer = new Explorer((points, strategy, certified) => {
  page("workspace")
  selectMode(certified?.mode ?? "fast", false)
  load(points, "custom", strategy, certified)
  if (certified) {
    if (certified.mode === "interval") {
      $("gap").value = "1e-7"
      $("budget").value = certified.certificate.cover.budget
    } else {
      $("literal").checked = certified.certificate.allFaces
    }
    show(certified, true)
  }
  window.scrollTo(0, 0)
})
function page(key) {
  activePage = key
  all("[data-page]").forEach((btn) => {
    const active = btn.dataset.page === key
    btn.classList.toggle("active", active)
    $(btn.dataset.page).hidden = !active
  })
  if (key === "explorer") explorer.open(result?.geometry.triangle[2])
}
all("[data-page]").forEach((btn) => (btn.onclick = () => page(btn.dataset.page)))
$("research").onclick = () => $("notes").showModal()
$("close").onclick = () => $("notes").close()
function menu(show) {
  $("exports").hidden = !show
  $("export").setAttribute("aria-expanded", show)
  all("[data-save]").forEach((btn) => {
    const exp = ["map", "series"].includes(btn.dataset.save)
    if (btn.dataset.save === "report")
      btn.firstChild.textContent =
        mode === "fast"
          ? "Numerical sample "
          : mode === "interval"
            ? "Interval + certificate "
            : "Exact result + certificate "
    if (btn.dataset.save === "points")
      btn.firstChild.textContent = plot.unit ? "Unit-frame vertices " : "Polygon vertices "
    btn.hidden = exp !== (activePage === "explorer")
    btn.disabled = exp
      ? !(btn.dataset.save === "map" ? explorer.data : explorer.series)
      : !result || result.preview
  })
}
$("export").onclick = () => menu($("exports").hidden)
document.addEventListener("click", (e) => {
  if (!e.target.closest(".popup")) menu(false)
})
document.addEventListener("keydown", (e) => {
  if (e.key === "Escape") menu(false)
})
all("[data-save]").forEach(
  (btn) =>
    (btn.onclick = () => {
      const what = btn.dataset.save
      menu(false)
      if (what === "map" || what === "series") return explorer.save(what)
      if (!result) return toast("Run the solver before exporting.")
      if (what === "svg") download("vibemath-geometry.svg", plot.export(), "image/svg+xml")
      if (what === "report")
        download("vibemath-" + mode + ".json", JSON.stringify(result, null, 2), "application/json")
      if (what === "points") {
        const g = plot.unit ? result.geometry.unit : result.geometry
        const csv = [
          plot.unit ? "entity,vertex,unit_x_approx,unit_y_approx" : "entity,vertex,x_approx,y_approx",
        ]
        ;[plot.unit ? plot.drawingPoints : g.vertices, ...g.pieces, g.line].forEach((pts, k) =>
          pts.forEach(([x, y], i) => {
            csv.push([["triangle", "piece1", "piece2", "separator"][k], i + 1, x, y].join(","))
          }),
        )
        download("vibemath-vertices.csv", csv.join("\n"), "text/csv")
      }
    }),
)
api("info")
  .then((info) => (kernelReady = info.kernel))
  .catch(() => {})
selectMode("fast")
