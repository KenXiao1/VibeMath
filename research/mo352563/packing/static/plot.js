import { $, all, letters, fmt, xyz } from "./common.js"

const fill = ["#6486f3", "#51c5b0"],
  edge = ["#315be0", "#069982"]
const poly = (pts, attrs) =>
  `<polygon points="${pts.map((p) => p.join(",")).join(" ")}" ${attrs} stroke-linejoin="round"/>`
const line = (x, y, u, v, attrs) => `<line x1="${x}" y1="${y}" x2="${u}" y2="${v}" ${attrs}/>`
const label = (x, y, t, attrs = "") =>
  `<text x="${x}" y="${y}" dominant-baseline="central" text-anchor="middle" ${attrs}>${t}</text>`
const bounds = (pts) => {
  const xs = pts.map((p) => p[0]),
    ys = pts.map((p) => p[1])
  const l = Math.min(...xs),
    r = Math.max(...xs),
    a = Math.min(...ys),
    b = Math.max(...ys)
  return { x: (l + r) / 2, y: (a + b) / 2, w: r - l, h: b - a }
}
function fit(pts, w, h, px = 52, py = 48) {
  const box = bounds(pts)
  const scale = Math.min(
    box.w ? (w - 2 * px) / box.w : Infinity,
    box.h ? (h - 2 * py) / box.h : Infinity,
  )
  return { x: box.x, y: box.y, k: Number.isFinite(scale) && scale > 0 ? scale : 1 }
}
function centroid(pts) {
  let a = 0,
    x = 0,
    y = 0
  pts.forEach(([u, v], i) => {
    const [r, s] = pts[(i + 1) % pts.length],
      d = u * s - r * v
    a += d
    x += (u + r) * d
    y += (v + s) * d
  })
  return a ? [x / (3 * a), y / (3 * a)] : pts[0]
}
function spacing(k) {
  const target = 65 / k,
    pow = 10 ** Math.floor(Math.log10(target))
  return [1, 2, 5, 10].find((n) => n * pow >= target * 0.72) * pow
}
function grid(w, h, { x, y, k }) {
  const major = spacing(k),
    step = major / (major * k < 68 ? 3 : 5),
    ox = w / 2 - x * k,
    oy = h / 2 + y * k
  const divisions = Math.round(major / step)
  if (!(step * k > 0) || Math.max(Math.abs(ox), Math.abs(oy)) > 1e12) return ""
  let result = "",
    labels = ""
  for (const axis of [0, 1]) {
    const start = axis ? oy : ox,
      extent = axis ? h : w,
      count = Math.ceil(extent / (step * k)) + 2
    const first = Math.floor(-start / (step * k))
    for (let m = 0; m <= count; m++) {
      const index = first + m,
        pos = start + index * step * k,
        bold = index % divisions === 0
      const color = index === 0 ? "#acb9ce" : bold ? "#dce4f0" : "#eef2f8"
      result += axis
        ? line(0, pos, w, pos, `stroke="${color}"`)
        : line(pos, 0, pos, h, `stroke="${color}"`)
      const value = +(step * index * (axis ? -1 : 1)).toPrecision(6)
      if (!bold || pos < 12 || pos > extent - 14 || value === 0) continue
      const tx = axis ? Math.max(20, Math.min(w - 24, ox - 19)) : pos
      const ty = axis ? pos : Math.max(14, Math.min(h - 14, oy + 18))
      labels += label(tx, ty, fmt(value, 5))
    }
  }
  return `<g shape-rendering="crispEdges">${result}</g><g font-family="Arial,sans-serif" font-size="11" fill="#8492a9">${labels}</g>`
}
const definitions = `<defs>
<pattern id="wastePattern" width="6" height="6" patternUnits="userSpaceOnUse" patternTransform="rotate(32)"><rect width="6" height="6" fill="#ffe5ab"/><path d="M0 0V6" stroke="#e9a332" stroke-width="2.2"/></pattern>
<linearGradient id="p0" x1="0" y1="0" x2="0.2" y2="1"><stop stop-color="#8daafd"/><stop offset="1" stop-color="#6688f0"/></linearGradient>
<linearGradient id="p1" x1="0" y1="0" x2="0.2" y2="1"><stop stop-color="#79deca"/><stop offset="1" stop-color="#4bc2ae"/></linearGradient>
</defs>`
const layers = { p: true, q: true, waste: true, line: true, grid: true }
function shapes(pts, g, screen, w) {
  let out = poly(pts, 'fill="#ffffff"')
  if (g) {
    const pieces = g.pieces.map((ps) => ps.map(screen))
    if (layers.waste) {
      const d = [pts, ...pieces].map((ps) => "M" + ps.map((p) => p.join(" ")).join("L") + "Z").join("")
      out += `<path fill-rule="evenodd" d="${d}" fill="url(#wastePattern)"/>`
    }
    pieces.forEach((ps, i) => {
      if (!layers[i ? "q" : "p"]) return
      out += poly(ps, `fill="url(#p${i})" stroke="${edge[i]}" stroke-width="1.6"`)
      const [x, y] = centroid(ps)
      if (Math.min(bounds(ps).h, bounds(ps).w) > 48)
        out += label(
          x,
          y,
          i ? "P₂" : "P₁",
          `font-family="Georgia,serif" font-style="italic" font-size="${w > 600 ? 24 : 19}" fill="${i ? "#075949" : "#173781"}"`,
        )
    })
    if (layers.line) {
      const [[x, y], [u, v]] = g.line.map(screen)
      const ext = 33 / (Math.hypot(u - x, v - y) || 1),
        dx = (u - x) * ext,
        dy = (v - y) * ext
      out += line(
        x - dx,
        y - dy,
        u + dx,
        v + dy,
        'stroke="#1a283f" stroke-width="1.8" stroke-dasharray="6 5"',
      )
    }
  }
  return out + poly(pts, 'stroke="#23324e" stroke-width="2" fill="none"')
}
export function miniature(polys, w = 150, h = 88, colors = fill, pad = 6) {
  const cam = fit(polys.flat(), w, h, pad, pad)
  const screen = ([x, y]) => [w / 2 + (x - cam.x) * cam.k, h / 2 - (y - cam.y) * cam.k]
  return polys
    .map((p, i) =>
      poly(
        p.map(screen),
        `fill="${colors[i]}" stroke="${i === 0 && colors[0] === "#ffdfa4" ? "#b77a21" : colors[i]}" fill-opacity=".72" stroke-width="1.45"`,
      ),
    )
    .join("")
}

export class Plot {
  constructor(edit) {
    this.svg = $("scene")
    this.edit = edit
    this.points = [
      [0, 0],
      [10, 0],
      [4.2, 6.7],
    ]
    this.layers = layers
    this.stretch = false
    this.fit()
    new ResizeObserver(() => {
      if (!this.drag && this.svg.clientWidth) this.fit()
    }).observe(this.svg)
    this.svg.addEventListener("pointerdown", (e) => this.down(e))
    this.svg.addEventListener("pointermove", (e) => this.move(e))
    for (const type of ["pointerup", "pointercancel", "lostpointercapture"])
      this.svg.addEventListener(type, (e) => this.up(e))
    this.svg.addEventListener("keydown", (e) => this.key(e))
    this.svg.addEventListener("pointerleave", () => ($("cursor").textContent = ""))
    this.svg.addEventListener(
      "wheel",
      (e) => {
        if (!e.ctrlKey && !e.metaKey) return
        e.preventDefault()
        this.zoom(e.deltaY < 0 ? 1.12 : 1 / 1.12)
      },
      { passive: false },
    )
    $("plus").onclick = () => this.zoom(1.25)
    $("minus").onclick = () => this.zoom(0.8)
    $("fit").onclick = () => this.fit()
    $("stretch").onclick = () => {
      this.stretch = !this.stretch
      this.fit()
    }
    all("[data-layer]").forEach(
      (btn) =>
        (btn.onclick = () => {
          const key = btn.dataset.layer
          btn.setAttribute("aria-pressed", (layers[key] = !layers[key]))
          this.draw()
        }),
    )
  }
  set(points, result, refit = false) {
    this.points = points
    this.result = result
    // Do not subtract two nearly equal world coordinates when that can
    // lose the altitude. The server projects from the exact unit frame.
    const unitBefore = this.unit
    this.unit = false
    if (result) {
      const [a, b] = result.order.map((i) => points[i])
      const length = Math.hypot(b[0] - a[0], b[1] - a[1])
      const error = Number.EPSILON * Math.max(...points.flat().map(Math.abs))
      this.unit = !length || error >= length * result.geometry.triangle[2][1] * 1e-5
    }
    if (this.unit !== unitBefore) refit = true
    const thin = result?.geometry.triangle[2][1] < 0.16
    if (!thin && this.stretch) {
      this.stretch = false
      refit = true
    }
    $("stretch").hidden = !thin
    if (refit || !this.cam) this.fit()
    else this.draw()
  }
  get drawingPoints() {
    if (!this.unit && !this.stretch) return this.points
    const { order, geometry } = this.result
    return [0, 1, 2].map((i) => geometry.triangle[order.indexOf(i)])
  }
  fit() {
    this.w = this.svg.clientWidth || 800
    this.h = this.svg.clientHeight || 440
    this.transform = (p) => p
    if (this.stretch && this.result) {
      const height = this.result.geometry.triangle[2][1]
      this.transform = ([u, v]) => [u, 0.42 * (v / height)]
    }
    this.cam = fit(
      this.drawingPoints.map(this.transform),
      this.w,
      this.h,
      this.w < 500 ? 43 : 60,
      this.w < 500 ? 40 : 49,
    )
    this.baseZoom = this.cam.k
    this.draw()
  }
  zoom(factor) {
    const k = this.cam.k * factor
    if (k >= this.baseZoom / 10 && k <= this.baseZoom * 20) {
      this.cam.k = k
      this.draw()
    }
  }
  render(w, h, cam, exporting = false) {
    const screen = (p) => {
      const [u, v] = this.transform(p)
      return [w / 2 + (u - cam.x) * cam.k, h / 2 - (v - cam.y) * cam.k]
    }
    const pts = this.drawingPoints.map(screen)
    const g = this.unit || this.stretch ? this.result.geometry.unit : this.result?.geometry
    const draggable = !exporting && !this.stretch && !this.unit
    const cx = pts.reduce((n, p) => n + p[0] / 3, 0),
      cy = pts.reduce((n, p) => n + p[1] / 3, 0)
    const sep = g?.line.map(screen)
    let out = definitions + `<rect width="100%" height="100%" fill="#fbfcff"/>`
    if (layers.grid && !this.stretch) out += grid(w, h, cam)
    out += shapes(pts, g, screen, w)
    pts.forEach(([x, y], i) => {
      let a = Math.atan2(y - cy, x - cx)
      if (sep && layers.line) {
        const [[u, v], [r, s]] = sep
        const dist = (angle) =>
          ((x - u + 22 * Math.cos(angle)) * (s - v) - (y - v + 23 * Math.sin(angle)) * (r - u)) /
          (Math.hypot(s - v, r - u) || 1)
        if (Math.abs(dist(a)) < 12)
          a += Math.abs(dist(a + 0.55)) > Math.abs(dist(a - 0.55)) ? 0.55 : -0.55
      }
      const dx = 22 * Math.cos(a),
        dy = 23 * Math.sin(a)
      const attrs = !draggable
        ? ""
        : `data-index="${i}" tabindex="0" role="button" aria-label="Vertex ${letters[i]}, ${xyz(this.points[i])}. Use arrow keys to move."`
      out += `<g transform="translate(${x} ${y})" class="handle ${this.drag?.index === i ? "drag" : ""}" ${attrs}>
       ${draggable ? '<circle r="18" fill="transparent"/><circle class="halo" r="13" fill="#315bea" fill-opacity=".18"/>' : ""}
       <circle r="6.5" fill="white" stroke="#192945" stroke-width="2.5"/>
       ${label(dx, dy, letters[i], 'font-style="italic" font-size="18" font-family="Georgia,serif" fill="#172844" stroke="#fbfcff" stroke-width="4" paint-order="stroke"')}</g>`
    })
    if (this.stretch || this.unit)
      out += label(
        w / 2,
        17,
        this.stretch ? "Stretched view · angles distorted" : "Unit frame · limited display precision",
        'font-family="Arial" font-size="12" fill="#52617a"',
      )
    return out
  }
  draw() {
    const focus = document.activeElement?.dataset?.index
    $("stretch").textContent = this.stretch ? "Restore true scale" : "Stretch short axis"
    this.svg.innerHTML = this.render(this.w, this.h, this.cam)
    if (focus !== undefined)
      this.svg.querySelector(`[data-index="${focus}"]`)?.focus({ preventScroll: true })
  }
  export() {
    const cam = fit(this.drawingPoints.map(this.transform), 1200, 780, 80, 65)
    return `<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="780" viewBox="0 0 1200 780"><title>VibeMath MO-352563 · ${this.result.evidence} · rounded drawing</title>${this.render(1200, 780, cam, true)}</svg>`
  }
  at(e) {
    const r = this.svg.getBoundingClientRect(),
      { x, y, k } = this.cam
    return [x + (e.clientX - r.left - this.w / 2) / k, y - (e.clientY - r.top - this.h / 2) / k]
  }
  down(e) {
    if (this.drag || e.button !== 0) return
    const node = e.target.closest("[data-index]")
    const index = node ? +node.dataset.index : null
    this.drag = {
      id: e.pointerId,
      index,
      pos: this.at(e),
      origin: this.points[index],
      cam: { ...this.cam },
      client: [e.clientX, e.clientY],
    }
    this.svg.setPointerCapture(e.pointerId)
  }
  move(e) {
    const pos = this.at(e),
      d = this.drag
    if (!this.stretch) $("cursor").textContent = xyz(pos.map((x) => +x.toFixed(4)))
    if (!d || d.id !== e.pointerId) return
    if (d.index === null) {
      this.cam.x = d.cam.x - (e.clientX - d.client[0]) / d.cam.k
      this.cam.y = d.cam.y + (e.clientY - d.client[1]) / d.cam.k
      this.draw()
      return
    }
    const step = 10 ** (Math.floor(Math.log10(spacing(this.cam.k))) - (e.shiftKey ? 1 : 3))
    const p = pos.map(
      (v, j) => +(Math.round((d.origin[j] + v - d.pos[j]) / step) * step).toPrecision(12),
    )
    d.changed = true
    d.last = p
    this.edit(d.index, p, true)
  }
  up(e) {
    const d = this.drag
    if (!d || d.id !== e.pointerId) return
    this.drag = null
    if (d.index !== null && d.changed) this.edit(d.index, d.last, false)
    this.draw()
  }
  key(e) {
    const i = e.target.dataset.index,
      dir = { ArrowUp: [0, 1], ArrowDown: [0, -1], ArrowLeft: [-1, 0], ArrowRight: [1, 0] }[e.key]
    if (i == null || !dir) return
    e.preventDefault()
    this.edit(
      +i,
      this.points[i].map(
        (v, j) => +(v + (dir[j] * spacing(this.cam.k)) / (e.shiftKey ? 10 : 100)).toPrecision(12),
      ),
      false,
    )
  }
}
