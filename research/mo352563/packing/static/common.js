export const $ = (id) => document.getElementById(id)
export const all = (selector) => Array.from(document.querySelectorAll(selector))
export const letters = "ABC"
export const names = {
  reflection: "Perpendicular reflection",
  apexGlide: "Apex glide",
  baseGlide: "Right endpoint glide",
  rotation: "Half-angle rotation",
}
export const fmt = (n, digits = 6) => {
  if (n == null || !Number.isFinite(n)) return "—"
  if (n !== 0 && (Math.abs(n) < 10 ** -digits || Math.abs(n) >= 1e7)) return n.toExponential(3)
  return String(+n.toFixed(digits))
}
export const pct = (n, d = 5) => (n * 100).toFixed(d) + "%"
export const esc = (text) =>
  String(text)
    .replaceAll("&", "&amp;")
    .replaceAll("<", "&lt;")
    .replaceAll(">", "&gt;")
    .replaceAll('"', "&quot;")
export const xyz = (p) => p.map((x) => fmt(x)).join(", ")
export const paths = {
  triangle: "M12 3 2 20h20Z M12 3v17",
  heat: "M3 3h7v7H3zM14 3h7v7h-7zM3 14h7v7H3zM14 14h7v7h-7z M14 17.5h7 M17.5 14v7",
  book: "M12 6Q7 3 2 5v14q5-2 10 1 5-3 10-1V5q-5-2-10 1v14",
  download: "M12 3v12m-5-5 5 5 5-5M3 15v5h18v-5",
  down: "m6 9 6 6 6-6",
  shapes: "M4 3h6v6H4zM17 3l4 6h-8z M6 14a3.5 3.5 0 1 0 .1 0M14 14h6v6h-6z",
  reset: "M3 4v6h6M3 10a9 9 0 1 1 2 8",
  plus: "M5 12h14M12 5v14",
  minus: "M5 12h14",
  fit: "M3 9V4h5m8 0h5v5m0 6v5h-5m-8 0H3v-5",
  grid: "M4 3h16a1 1 0 0 1 1 1v16a1 1 0 0 1-1 1H4a1 1 0 0 1-1-1V4a1 1 0 0 1 1-1M9 3v18m6-18v18M3 9h18M3 15h18",
  vertices:
    "M10 5a2 2 0 1 0 4 0 2 2 0 1 0-4 0M2 19a2 2 0 1 0 4 0 2 2 0 1 0-4 0M18 19a2 2 0 1 0 4 0 2 2 0 1 0-4 0M11 7 5 17m8-10 6 10M6 19h12",
  mouse: "M4 3l16 7-7 2 5 7-3 2-5-7-4 6Z",
  settings:
    "M3 7h4m5 0h9M3 17h10m5 0h3M7 7a2.5 2.5 0 1 0 5 0 2.5 2.5 0 1 0-5 0M13 17a2.5 2.5 0 1 0 5 0 2.5 2.5 0 1 0-5 0",
  play: "M6 4 20 12 6 20Z",
  stop: "M5 5H19V19H5z",
  inspect: "M3 6l9-4 9 4-9 4zM3 12l9 4 9-4M3 18l9 4 9-4",
  curve: "M3 3v18h18M6 6c2 9 7 10 14 11",
  arrow: "M4 12h16m-6-6 6 6-6 6",
  external: "M6 18 18 6M7 6h11v11",
  x: "M5 5l14 14M5 19 19 5",
}
export function icon(name) {
  return `<svg aria-hidden="true" viewBox="0 0 24 24" fill="${["play", "stop"].includes(name) ? "currentColor" : "none"}" stroke="currentColor" stroke-linecap="round" stroke-linejoin="round"><path d="${paths[name]}"/></svg>`
}
export async function api(path, payload, signal) {
  const opts = payload
    ? { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(payload) }
    : {}
  const resp = await fetch("/api/" + path, { ...opts, signal })
  const body = await resp.json()
  if (!resp.ok) throw new Error(body.error || "Request failed.")
  return body
}
export async function job(payload, signal, update) {
  const { id } = await api("jobs", payload)
  const stop = () => fetch("/api/jobs/" + id, { method: "DELETE", keepalive: true }).catch(() => {})
  if (signal.aborted) {
    stop()
    signal.throwIfAborted()
  }
  signal.addEventListener("abort", stop, { once: true })
  try {
    for (;;) {
      const res = await api("jobs/" + id, null, signal)
      if (res.status === "complete") return res.result
      if (!["running", "queued"].includes(res.status)) throw new Error(res.message)
      update(res)
      await new Promise((resolve) => setTimeout(resolve, 170))
    }
  } finally {
    signal.removeEventListener("abort", stop)
  }
}
export function download(filename, text, type) {
  const a = document.createElement("a")
  a.href = URL.createObjectURL(new Blob([text], { type }))
  a.download = filename
  a.click()
  setTimeout(() => URL.revokeObjectURL(a.href), 2000)
}
let timer
export function toast(text) {
  $("toast").textContent = text
  $("toast").hidden = false
  clearTimeout(timer)
  timer = setTimeout(() => ($("toast").hidden = true), 3400)
}
