import { $, all, api, job, fmt, pct, names, download, esc } from "./common.js"
import { miniature } from "./plot.js"
const ids = Object.keys(names),
  colors = ["#9665b7", "#3a64df", "#139f93", "#df9135"]
const ramp = ["#563c8d", "#455cb4", "#327ec3", "#219eae", "#52b98d", "#a8d86c", "#f7e486"]
const gainRamp = ["#e9eff8", "#b6def1", "#6ebfd8", "#3c91c1", "#3a65b6", "#45378a"]
const points = (x) => (x * 100).toFixed(5) + " pp"
const K = (18 - 8 * Math.SQRT2) / 7,
  t0 = 1 - (1 + 2 * Math.SQRT2) / 7
function color(fraction, ramp) {
  const n = Math.min(1, Math.max(0, fraction)) * (ramp.length - 1)
  const k = Math.min(ramp.length - 2, Math.floor(n))
  const args = [1, 3, 5].map((j) => {
    const a = parseInt(ramp[k].slice(j, j + 2), 16),
      b = parseInt(ramp[k + 1].slice(j, j + 2), 16)
    return Math.round(a + (n - k) * (b - a))
  })
  return "rgb(" + args.join(",") + ")"
}
const triangle = (t, h) => [
  [0, 0],
  [1, 0],
  [t, h],
]

export class Explorer {
  constructor(open) {
    this.apply = open
    this.selected = { t: 0.42, h: 0.67 }
    this.canvas = $("map")
    this.focused = false
    $("focusMap").onclick = () => {
      this.focused = !this.focused
      this.fetch()
    }
    this.canvas.onclick = (e) => this.pick(e)
    this.canvas.onmousemove = (e) => this.hover(e)
    this.canvas.onmouseleave = () => {
      this.highlight = null
      this.draw()
    }
    this.canvas.onkeydown = (e) => this.key(e)
    new ResizeObserver(() => this.draw()).observe(this.canvas)
    $("openSample").onclick = () => this.apply(this.points(), this.strategy)
    $("layer").onchange = $("resolution").onchange = () => this.fetch()
    $("runSeries").onclick = () => this.sweep()
    for (const id of ["seriesMode", "seriesX", "steps", "seriesTime"]) {
      $(id).addEventListener("input", () => {
        this.series = null
        $("experimentResult").textContent = "Run the experiment with the selected settings."
      })
    }
    $("seriesMode").onchange = () => {
      const exact = $("seriesMode").value === "exact"
      $("sweepLimit").hidden = !exact
      $("seriesX").options[0].textContent = exact ? "Algebraic t₀" : "Near t₀ ≈ 0.453082"
    }
    $("locateGain").onclick = () => {
      const { index, layers } = this.data
      const peak = layers.gain.indexOf(Math.max(...layers.gain))
      this.selected = this.sample(index[peak])
      this.highlight = null
      this.preview()
      this.draw()
    }
  }
  open(apex) {
    if (apex && apex.join(",") !== this.previous) {
      this.previous = apex.join(",")
      this.selected = { t: apex[0], h: apex[1] }
      if (apex[0] < 0.4 || apex[1] > 0.175) this.focused = false
    }
    this.preview()
    this.fetch()
    if (!this.initialised) {
      this.initialised = true
      this.sweep()
    }
  }
  points() {
    const { t, h, tx, hy } = this.selected
    return triangle(tx ?? t, hy ?? h)
  }
  async fetch() {
    const n = Number($("resolution").value),
      search = ["gain", "search"].includes($("layer").value)
    const token = (this.token = Symbol())
    this.highlight = null
    $("locateGain").hidden = true
    $("focusMap").setAttribute("aria-pressed", this.focused)
    $("focusMap").textContent = this.focused ? "Full domain" : "Zoom near t₀"
    if (
      this.data?.nx === n &&
      this.data.focus === this.focused &&
      (!search || this.data.layers.search)
    ) {
      this.draw()
      return
    }
    this.data = this.lookup = null
    this.canvas.getContext("2d").clearRect(0, 0, this.canvas.width, this.canvas.height)
    $("sampleCount").textContent = "Computing…"
    $("mapInfo").textContent = "Computing the sampled grid…"
    $("scale").replaceChildren()
    try {
      const data = await api(
        `heatmap?resolution=${n}&search=${search ? 1 : 0}&focus=${this.focused ? 1 : 0}`,
      )
      if (this.token !== token) return
      this.data = data
      this.lookup = new Map(data.index.map((x, i) => [x, i]))
      if (data.focus && (this.selected.t < 0.4 || this.selected.h > 0.175)) {
        const col = Math.floor((t0 * data.denominator - data.left) / 2)
        const row = Math.floor((0.1 * data.denominator) / 2)
        this.selected = this.sample(row * data.nx + col)
        this.preview()
      }
      this.draw()
    } catch (e) {
      if (this.token === token) {
        $("mapInfo").textContent = e.message
        $("sampleCount").textContent = "Unavailable"
      }
    }
  }
  sample(index) {
    const { nx, left, denominator } = this.data
    const x = left + 2 * (index % nx) + 1
    const y = 2 * Math.floor(index / nx) + 1
    return {
      t: x / denominator,
      h: y / denominator,
      tx: `${x}/${denominator}`,
      hy: `${y}/${denominator}`,
    }
  }
  location(e) {
    if (!this.frame || !this.lookup) return
    const rect = this.canvas.getBoundingClientRect(),
      { x, y, k } = this.frame,
      n = this.data.nx,
      step = (2 * k) / this.data.denominator
    const a = Math.floor((e.clientX - rect.left - x) / step),
      b = Math.floor((y - e.clientY + rect.top) / step)
    if (a < 0 || a >= n || !this.lookup.has(b * n + a)) return
    return b * n + a
  }
  hover(e) {
    const index = this.location(e)
    if (index !== this.highlight) {
      this.highlight = index
      this.draw()
    }
  }
  pick(e) {
    const i = this.location(e)
    if (i === undefined) return
    this.selected = this.sample(i)
    this.preview()
    this.draw()
  }
  key(e) {
    const dirs = { ArrowUp: [0, 1], ArrowDown: [0, -1], ArrowLeft: [-1, 0], ArrowRight: [1, 0] }
    if (!dirs[e.key] || !this.data) return
    e.preventDefault()
    const n = this.data.nx,
      [dx, dy] = dirs[e.key]
    const { denominator, left, ny } = this.data
    const x = Math.min(n - 1, Math.floor((this.selected.t * denominator - left) / 2)) + dx
    const y = Math.min(ny - 1, Math.floor((this.selected.h * denominator) / 2)) + dy
    const i = y * n + x
    if (x < 0 || x >= n || !this.lookup.has(i)) return
    this.selected = this.sample(i)
    this.highlight = null
    this.preview()
    this.draw()
  }
  draw() {
    const canvas = this.canvas,
      ctx = canvas.getContext("2d"),
      w = canvas.clientWidth,
      h = canvas.clientHeight
    if (!this.data || !w) return
    const { nx, ny, index, layers, left, denominator, focus } = this.data,
      layer = $("layer").value
    if (!layers[layer]) return
    const dpr = window.devicePixelRatio || 1
    canvas.width = w * dpr
    canvas.height = h * dpr
    ctx.scale(dpr, dpr)
    const xmin = left / denominator,
      span = (2 * nx) / denominator,
      ymax = (2 * ny) / denominator
    const k = Math.min((h - 66) / ymax, (w - 86) / span),
      x = (w - k * span) / 2 + 7,
      y = h - 40
    this.frame = { x, y, k }
    const px = (t) => x + (t - xmin) * k,
      py = (b) => y - b * k
    const step = (2 * k) / denominator,
      winner = layer === "winner"
    const gain = layer === "gain"
    const low = gain ? 0 : ["search", "best"].includes(layer) ? K : Math.min(...layers[layer])
    const high = gain ? Math.max(...layers.gain) : 1
    const palette = gain ? gainRamp : ramp
    const indexColor = (j) =>
      winner ? colors[layers.winner[j]] : color((layers[layer][j] - low) / (high - low || 1), palette)
    $("sampleCount").textContent = index.length.toLocaleString() + " samples"
    ctx.lineWidth = 1
    ctx.strokeStyle = "#d8dee9"
    ctx.fillStyle = "#65748a"
    ctx.font = "11px -apple-system, Arial"
    ctx.textAlign = "center"
    for (let i = 0; i <= 8; i++) {
      const delta = (i * span) / 5,
        labelX = xmin + delta
      if (i <= 5) {
        ctx.fillText(labelX.toFixed(focus ? 2 : 1), px(labelX), y + 16)
        ctx.beginPath()
        ctx.moveTo(px(labelX), y)
        ctx.lineTo(px(labelX), py(ymax))
        ctx.stroke()
      }
      ctx.fillText(delta.toFixed(focus ? 2 : 1), x - 19, py(delta) + 4)
      ctx.beginPath()
      ctx.moveTo(x, py(delta))
      ctx.lineTo(px(0.5), py(delta))
      ctx.stroke()
    }
    ctx.fillText("h", x - 19, py(ymax) - 4)
    ctx.fillText("t", px(0.5) + 20, y + 16)
    index.forEach((a, j) => {
      ctx.fillStyle = indexColor(j)
      ctx.fillRect(x + (a % nx) * step, y - (Math.floor(a / nx) + 1) * step, step + 0.45, step + 0.45)
    })
    ctx.strokeStyle = "#334867"
    ctx.beginPath()
    if (focus) ctx.rect(x, py(ymax), span * k, ymax * k)
    else {
      for (let i = 0; i <= 250; i++) {
        const t = 0.5 * (i / 250) ** 2
        ctx.lineTo(px(t), py(Math.sqrt(t * (2 - t))))
      }
      ctx.lineTo(px(0.5), y)
      ctx.lineTo(x, y)
    }
    ctx.stroke()
    ctx.fillStyle = "#172740"
    ctx.font = "17px Georgia"
    ctx.fillText("★", px(t0), y + 5)
    const mark = (p, r) => {
      ctx.beginPath()
      ctx.arc(px(p.t), py(p.h), r, 0, 2 * Math.PI)
      ctx.fillStyle = "#1a2b4a"
      ctx.fill()
      ctx.strokeStyle = "white"
      ctx.lineWidth = 2
      ctx.stroke()
    }
    mark(this.selected, 6)
    if (this.highlight != null && this.lookup.has(this.highlight)) {
      const sample = this.sample(this.highlight),
        j = this.lookup.get(this.highlight)
      mark(sample, 4)
      const text = winner
        ? names[ids[layers.winner[j]]]
        : gain
          ? points(layers.gain[j])
          : pct(layers[layer][j])
      ctx.fillStyle = "#1d2c46"
      ctx.font = "12px -apple-system, Arial"
      ctx.fillText(`t ${fmt(sample.t, 4)}   h ${fmt(sample.h, 4)}    ·    ${text}`, w / 2, 16)
    }
    $("scale").innerHTML = winner
      ? ids.map((id, i) => `<span style="color:${colors[i]}">● ${names[id]}</span>`).join("")
      : `${gain ? "0 pp" : pct(low, 2)} <i style="background:linear-gradient(to right,${palette.join(",")})"></i> ${gain ? points(high) : "100%"}`
    $("locateGain").hidden = !gain
    $("mapInfo").textContent =
      (gain
        ? "Numerical gain in percentage points over the best named construction. The selected shape runs a finer search."
        : layer === "search"
          ? "Numerical grid over 12 charts, 91 directions per chart plus explicit strategies and tilted reflections."
          : "Numerical values of explicit constructions. These need not be globally optimal.") +
      " The star marks the limiting apex at zero height."
  }
  async preview(strategy = null) {
    const token = (this.previewToken = Symbol())
    this.strategy = strategy
    if (!strategy) {
      this.best = null
      $("samplePlot").replaceChildren()
      $("comparisons").textContent = "Computing strategies…"
    }
    $("openSample").disabled = true
    const { t, h } = this.selected
    $("selection").textContent = `t = ${fmt(t, 7)}    h = ${fmt(h, 7)}`
    try {
      const report = await api("solve", { mode: "fast", vertices: this.points(), strategy })
      if (this.previewToken !== token) return
      $("openSample").disabled = false
      const g = report.geometry
      const svg = $("samplePlot")
      svg.setAttribute("viewBox", "0 0 400 200")
      // A true-scale preview eventually becomes less than one pixel high.
      // Keep the vertical exaggeration local to this annotated thumbnail.
      const factor = h < 0.1 ? 0.36 / h : 1
      const polygons = [g.vertices, ...g.pieces].map((poly) => poly.map(([x, y]) => [x, y * factor]))
      svg.innerHTML = miniature(
        polygons,
        400,
        factor === 1 ? 200 : 178,
        ["#ffdfa4", "#527df6", "#1cba9f"],
        9,
      )
      if (factor !== 1)
        svg.insertAdjacentHTML(
          "beforeend",
          `<text x="200" y="187" font-size="12" text-anchor="middle" fill="#52617a">Height ×${fmt(factor, 3)} · angles distorted</text>`,
        )
      const choices = Object.entries(report.strategies).sort((a, b) => b[1] - a[1])
      if (!strategy) this.best = g.coverage
      const gain = this.best - choices[0][1]
      if (gain > 5e-8) $("selection").textContent += "   ·   Fast gain +" + points(gain)
      choices.unshift(["search", this.best ?? g.coverage])
      $("comparisons").innerHTML = choices
        .map(
          ([id, score]) =>
            `<button class="rowbtn ${(strategy ?? "search") === id ? "selected" : ""}" data-strategy="${id}">
          <span>${names[id] || "Fast search"}</span><strong>${pct(score)}</strong>
          <i><b style="background:${colors[ids.indexOf(id)] || "#263c65"};width:${score * 100}%"></b></i></button>`,
        )
        .join("")
      all("[data-strategy]").forEach(
        (el) =>
          (el.onclick = () =>
            this.preview(el.dataset.strategy === "search" ? null : el.dataset.strategy)),
      )
    } catch (e) {
      if (this.previewToken === token) {
        $("comparisons").textContent = e.message
        $("samplePlot").replaceChildren()
      }
    }
  }
  async sweep() {
    if (this.running) {
      this.running.abort()
      return
    }
    const ctrl = (this.running = new AbortController())
    const t = $("seriesX").value === "limit" ? "limit" : (this.selected.tx ?? String(this.selected.t))
    const mode = $("seriesMode").value
    const output = $("experimentResult")
    const seconds = mode === "exact" ? Number($("seriesTime").value) : 60
    const options = ["seriesX", "seriesMode", "steps", "seriesTime"]
    options.forEach((id) => ($(id).disabled = true))
    output.textContent = "Preparing heights…"
    $("runSeries").textContent = "Stop experiment"
    this.series = null
    try {
      const res = await job(
        { task: "experiment", t, mode, seconds, steps: parseInt($("steps").value) },
        ctrl.signal,
        (state) =>
          (output.textContent = state.height
            ? `Computing h = ${state.height} · ${state.step} / ${state.total}${state.stage === "cad" ? " · CAD case " + state.case + " / " + state.cases : ""}`
            : "Preparing heights…"),
      )
      this.series = res
      this.drawSeries()
    } catch (e) {
      output.textContent = ctrl.signal.aborted ? "Experiment stopped." : e.message
    } finally {
      this.running = null
      options.forEach((id) => ($(id).disabled = false))
      $("runSeries").textContent = "Run experiment"
    }
  }
  drawSeries() {
    const { rows, t, mode } = this.series,
      cert = mode === "interval",
      cas = mode === "exact"
    const partial =
      this.series.stop === "complete"
        ? ""
        : `<p class="error">Partial series · ${rows.length} of ${this.series.steps} heights. ${esc(this.series.message)}</p>`
    const method = cas
      ? "CAS-verified optima. The graph and table show decimal approximations. Select a height for its exact solution and certificate."
      : cert
        ? "Rational subdivision, requested gap 10⁻⁷. Select a height for its certificate."
        : "Numerical estimates."
    const matches = cas
      ? ids.filter((name) => rows.every((r) => r.matchingStrategies.includes(name)))
      : []
    const agreement = matches.length
      ? `${matches.map((name) => names[name]).join(" and ")} ${matches.length === 1 ? "attains" : "attain"} the optimum at every displayed height. This comparison applies only to these samples.`
      : ""
    const yvals = rows
      .flatMap((r) => [r.gap, r.upperGap ?? r.gap])
      .filter((x) => x > 0)
      .map(Math.log10)
    let floor = Math.min(...yvals) - 0.5,
      ceil = Math.max(...yvals) + 0.5
    if (!Number.isFinite(floor)) {
      floor = -16
      ceil = -14
    }
    const x = (i) => (rows.length === 1 ? 212 : 67 + (i * 290) / (rows.length - 1)),
      y = (v) => (v > 0 ? 20 + ((ceil - Math.log10(v)) / (ceil - floor)) * 125 : 145)
    const path = rows.map((r, i) => `${i ? "L" : "M"}${x(i)} ${y(r.gap)}`).join("")
    const svg = `<svg viewBox="0 0 400 184" aria-label="Coverage gap versus altitude on logarithmic axes">
      ${[0, 0.5, 1].map((f) => `<path d="M60 ${20 + f * 125}h310" stroke="#d9dfec"/><text x="52" y="${24 + f * 125}" text-anchor="end" fill="#647488" font-size="11">${(10 ** (ceil - f * (ceil - floor))).toExponential(1)}</text>`).join("")}
      <path d="${path}" fill="none" stroke="#315bea" stroke-width="2.2"/>
      ${rows
        .map(
          (
            r,
            i,
          ) => `${cert ? `<path d="M${x(i)} ${y(r.gap)}V${y(r.upperGap)}" stroke="#149f8e" stroke-width="4"/>` : ""}
       <circle cx="${x(i)}" cy="${y(r.gap)}" r="4" fill="#315bea"/><text x="${x(i)}" y="165" font-size="11" text-anchor="middle">${r.h}</text>`,
        )
        .join("")}</svg>`
    $("experimentResult").innerHTML =
      `${partial}<p>t = ${esc(t)} · ${method} ${cas ? "" : "The t₀ preset uses a 30-place rational approximation."}</p>
    <div class="infoGrid"><div>${svg}<p>Coverage minus K versus height · log scales. ${cert ? "Blue shows the lower witness, green the interval." : ""} ${cas ? agreement : "Nonpositive rounded differences sit on the baseline."}</p></div>
    <div class="scroll"><table><thead><tr><th>h</th><th>${cert ? "Outward interval (%)" : "Coverage"}</th><th>${cert ? "Boxes" : "Gap to K"}</th>${cas ? "<th>Gap / h²</th><th>Degree</th>" : ""}</tr></thead><tbody>
    ${rows.map((r, i) => `<tr><td><button class="plain" data-height="${i}">${r.h} ↗</button></td><td>${cert ? r.bracket.join(" – ") : cas ? r.percent + "%" : pct(r.coverage, 10)}</td><td>${cert ? r.boxes + (r.met ? "" : " · limit") : r.gap.toExponential(3)}</td>${cas ? "<td>" + fmt(r.scaledGap, 7) + "</td><td>" + r.degree + "</td>" : ""}</tr>`).join("")}
    </tbody></table></div></div>`
    all("[data-height]").forEach(
      (el) =>
        (el.onclick = () =>
          this.apply(
            triangle(t, rows[+el.dataset.height].h),
            null,
            this.series.reports[+el.dataset.height],
          )),
    )
  }
  save(what) {
    if (what === "series")
      return download("vibemath-heights.json", JSON.stringify(this.series, null, 2), "application/json")
    const { index, layers } = this.data
    const keys = Object.keys(layers)
    const lines = [
      ["t", "h", ...keys, "t_exact", "h_exact"].join(","),
      ...index.map((n, i) => {
        const p = this.sample(n)
        return [
          p.t,
          p.h,
          ...keys.map((k) => (k === "winner" ? ids[layers[k][i]] : layers[k][i])),
          p.tx,
          p.hy,
        ].join(",")
      }),
    ]
    download("vibemath-shapes-numerical.csv", lines.join("\n"), "text/csv")
  }
}
