/* Optional end-to-end test. Run against a local instance with Playwright installed. */
const { chromium, webkit } = require("playwright")
const assert = require("node:assert/strict")
const fs = require("node:fs/promises")
const { tmpdir } = require("node:os")
const { join } = require("node:path")
const { execFileSync } = require("node:child_process")
const url = "http://127.0.0.1:" + (process.env.VIBEMATH_PORT || 8765) + "/"
const python = process.env.PYTHON || ".venv/bin/python"

async function tests(browser) {
  const errors = []
  const page = await browser.newPage({ viewport: { width: 1280, height: 880 }, acceptDownloads: true })
  page.on("pageerror", (error) => errors.push(error.message))
  page.on("console", (message) => {
    if (message.type() === "error" && !message.text().includes("400 (Bad Request)"))
      errors.push(message.text())
  })
  page.setDefaultTimeout(10000)
  const $ = (s) => page.locator(s)
  const text = (s) => $(s).textContent()
  const click = (s) => $(s).click()
  const ready = (label) =>
    page.waitForFunction((want) => document.getElementById("evidence").textContent === want, label, {
      timeout: 45000,
    })
  const download = async (kind) => {
    await click("#export")
    const [item] = await Promise.all([
      page.waitForEvent("download"),
      click('[data-save="' + kind + '"]'),
    ])
    const path = await item.path()
    return [path, await fs.readFile(path, "utf8")]
  }
  const verify = async () => {
    const [path, body] = await download("report")
    const report = JSON.parse(body)
    const msg = execFileSync(python, ["main.py", "verify", path], { encoding: "utf8" })
    assert.match(msg, /Passed/)
    return report
  }
  const screen = async (name) => {
    if (process.env.VIBEMATH_SHOTS)
      await page.screenshot({ path: join(tmpdir(), "vm-browser-" + name + ".png"), fullPage: true })
  }
  await page.goto(url)
  await ready("Numerical")
  assert.match(await text("#coverage"), /97.0718/)
  assert.equal(await $(".handle").count(), 3)
  assert.equal(await $(".mini").count(), 7)
  await click('[data-tab="faces"]')
  assert.equal(await $("#details tbody tr").count(), 7)
  await click('[data-tab="matrix"]')
  assert.match(await text("#details"), /slack/)
  await click('[data-tab="geometry"]')
  await click('[data-poly="W"]')
  assert.match(await $("#details h3").first().textContent(), /W/)
  await click('[data-layer="waste"]')
  assert.equal(await $('#scene path[fill="url(#wastePattern)"]').count(), 0)
  await click('[data-layer="waste"]')
  await click("#plus")
  await click("#minus")
  await click("#fit")
  const vertex = await $('[data-index="2"] circle[r="6.5"]').boundingBox()
  await page.mouse.move(vertex.x + 6, vertex.y + 6)
  await page.mouse.down()
  await page.mouse.move(vertex.x + 47, vertex.y + 26, { steps: 12 })
  await page.mouse.up()
  await ready("Numerical")
  assert.notEqual(await $("#p2x").inputValue(), "4.2")
  assert.notEqual(await $("#p2y").inputValue(), "6.7")
  await $('[data-index="0"]').press("ArrowLeft")
  await ready("Numerical")
  assert.notEqual(await $("#p0x").inputValue(), "0")
  await click("#reset")
  await ready("Numerical")
  assert.match((await download("svg"))[1], /<polygon/)
  assert.match((await download("points"))[1], /separator/)
  assert.equal(JSON.parse((await download("report"))[1]).certificate, undefined)
  await $("#p2y").fill("0")
  await page.waitForFunction(() => document.getElementById("message").textContent.includes("Zero area"))
  assert.equal(await text("#coverage"), "—")
  await $("#p2y").fill("67/10")
  await ready("Numerical")
  await click('[data-mode="interval"]')
  await $("#budget").fill("24")
  await click("#solve")
  await ready("Certified interval")
  assert.match(await text("#outcome"), /Box limit/)
  const coarse = await verify()
  assert.equal(coarse.interval.met, false)
  await $("#budget").fill("5000")
  assert.equal(await text("#coverage"), "—")
  assert.equal(await text("#evidence"), "Unsolved")
  await click("#solve")
  await ready("Certified interval")
  await click('[data-tab="proof"]')
  const interval = await verify()
  assert.equal(interval.interval.met, true)
  assert.ok(interval.interval.gap <= 1e-6)
  await screen("interval")
  for (const [i, x] of [
    "100000000000000000000",
    "100000000000000000010",
    "100000000000000000004.2",
  ].entries())
    await $("#p" + i + "x").fill(x)
  await click("#solve")
  await ready("Certified interval")
  assert.match(await text("#scene"), /Unit frame/)
  assert.match((await download("points"))[1], /unit_x_approx/)
  assert.equal((await verify()).exact.vertices[1][0], "100000000000000000010")
  await click("#reset")
  console.log("Passed drag, keyboard, degeneracy, geometry exports and both intervals")
  const info = await (await page.request.get(url + "api/info")).json()
  await click('[data-mode="exact"]')
  if (info.kernel && !process.env.SKIP_CAD) {
    await $("#seconds").fill("0.2")
    await click("#solve")
    await page.waitForFunction(() => document.getElementById("message").classList.contains("error"))
    assert.match(await text("#message"), /time/i)
    assert.equal(await text("#coverage"), "—")
    await $("#seconds").fill("60")
    await click("#solve")
    await click("#solve")
    assert.match(await text("#message"), /stopped/)
    await click("#solve")
    await ready("CAS verified")
    assert.match(await text("#outcome"), /Sqrt/)
    await click("#inspectCells")
    await $("#cellPick").selectOption("1")
    assert.ok((await $(".contacts rect[data-contact]").count()) > 0)
    await screen("cad")
    const exact = await verify()
    assert.ok(exact.cad.cells.length > 0)
    assert.equal(exact.geometry.pieces[0].length, 5)
    await click('[data-tab="proof"]')
    assert.match(await text("#details"), /Attains optimum/)
    assert.equal(exact.strategySigns.apexGlide, 0)
    await $("#p2x").fill("5")
    await $("#p2y").fill("5*sqrt(3)")
    await click("#solve")
    await ready("CAS verified")
    assert.match(await text("#coverage"), /100.0000/)
    await click('[data-tab="faces"]')
    assert.match(await text("#details"), /Singular/)
    console.log("Passed exact timeout, cancellation, CAD cells, replay and algebraic symmetry")
  }
  await click('[data-mode="fast"]')
  await $("#preset").selectOption("tilted")
  await ready("Numerical")
  assert.match(await text("#coverage"), /95\.6027/)
  await $("#p2x").fill("4.999999")
  await $("#p2y").fill("6")
  await ready("Numerical")
  assert.match(await text("#waste"), /<0\.0001/)
  await $("#preset").selectOption("thin")
  await ready("Numerical")
  await click("#stretch")
  assert.match(await text("#scene"), /Stretched/)
  await click("#stretch")
  await click('[data-page="explorer"]')
  await page.waitForFunction(() =>
    document.getElementById("sampleCount").textContent.includes("samples"),
  )
  await $("#map").click({ position: { x: 300, y: 320 } })
  await $("#map").press("ArrowRight")
  await $("#layer").selectOption("winner")
  await page.waitForFunction(() => document.getElementById("scale").textContent.includes("glide"))
  await $("#layer").selectOption("search")
  await page.waitForFunction(() =>
    document.getElementById("mapInfo").textContent.includes("91 directions"),
  )
  await $("#layer").selectOption("gain")
  await click("#locateGain")
  await page.waitForFunction(() =>
    document.getElementById("selection").textContent.includes("Fast gain"),
  )
  assert.match(await text("#scale"), /pp/)
  await screen("gain")
  await click("#focusMap")
  await page.waitForFunction(() =>
    /11,?200 samples/.test(document.getElementById("sampleCount").textContent),
  )
  await click("#locateGain")
  await page.waitForFunction(() =>
    document.getElementById("selection").textContent.includes("Fast gain"),
  )
  const zoomRows = (await download("map"))[1].trim().split("\n")
  assert.match(zoomRows[0], /t_exact,h_exact/)
  assert.equal(zoomRows.length, 11201)
  assert.ok(+zoomRows[1].split(",")[0] > 0.4)
  await $("#map").press("ArrowRight")
  await screen("zoom")
  await click('[data-strategy="rotation"]')
  await $('[data-strategy="rotation"].selected').waitFor()
  assert.match((await download("map"))[1], /winner,search,gain/)
  await $("#seriesMode").selectOption("interval")
  await $("#steps").selectOption("3 heights")
  await click("#runSeries")
  await page.waitForFunction(() => document.querySelectorAll("#experimentResult tbody tr").length === 3)
  const [seriesPath, seriesBody] = await download("series")
  const sequence = JSON.parse(seriesBody)
  assert.match(
    execFileSync(python, ["main.py", "verify", seriesPath], { encoding: "utf8" }),
    /3 heights/,
  )
  assert.equal(sequence.mode, "interval")
  assert.equal(sequence.rows.length, 3)
  await click('[data-height="2"]')
  await ready("Certified interval")
  assert.equal(await $("#p2y").inputValue(), "1e-3")
  assert.equal((await verify()).certificate.cover.lower, sequence.rows[2].lower)
  await click('[data-page="explorer"]')
  await page.waitForFunction(() =>
    document.getElementById("samplePlot").textContent.includes("angles distorted"),
  )
  if (info.kernel && !process.env.SKIP_CAD) {
    await $("#seriesMode").selectOption("exact")
    assert.equal(await $("#experimentResult tbody tr").count(), 0)
    await $("#seriesTime").fill("0.2")
    await click("#runSeries")
    await page.waitForFunction(() =>
      /time limit|timed out/i.test(document.getElementById("experimentResult").textContent),
    )
    assert.equal(await $("#experimentResult tbody tr").count(), 0)
    await $("#seriesTime").fill("120")
    await click("#runSeries")
    await page.waitForFunction(
      () => document.querySelectorAll("#experimentResult tbody tr").length === 3,
      undefined,
      { timeout: 125000 },
    )
    const sweep = JSON.parse((await download("series"))[1])
    assert.equal(sweep.mode, "exact")
    assert.equal(sweep.stop, "complete")
    assert.ok(sweep.t.includes("sqrt(2)"))
    assert.equal(sweep.rows[2].degree, 8)
    assert.deepEqual(sweep.rows[2].matchingStrategies, ["rotation"])
    await screen("exact-heights")
    await click('[data-height="2"]')
    await ready("CAS verified")
    assert.equal(await $("#p2x").inputValue(), sweep.t)
    await click("#inspectCells")
    assert.ok((await $(".contacts rect[data-contact]").count()) > 0)
    assert.deepEqual((await verify()).roots, sweep.reports[2].roots)
    await click('[data-page="explorer"]')
    console.log("Passed exact height sweep, timeout and restored CAD solution")
  }
  await click('[data-strategy="rotation"]')
  await $('[data-strategy="rotation"].selected').waitFor()
  await click("#openSample")
  await ready("Fixed direction")
  assert.match(await text("#outcome"), /Half-angle rotation/)
  await click("#solve")
  await ready("Numerical")
  await click("#research")
  assert.equal(await $("dialog").isVisible(), true)
  await page.keyboard.press("Escape")
  await click("#reset")
  await ready("Numerical")
  for (const width of [1440, 1100, 960, 880, 768, 640, 390, 320]) {
    await page.setViewportSize({ width, height: 840 })
    await page.waitForTimeout(70)
    assert.equal(await page.evaluate(() => document.documentElement.scrollWidth), width)
    const tabs = await $("#inspectTabs button").evaluateAll((nodes) =>
      nodes.map((el) => el.getBoundingClientRect().width),
    )
    assert.ok(tabs.every((x) => x > 40))
    if (width === 390) await screen("phone")
  }
  assert.deepEqual(errors, [])
  console.log("Passed shape map, comparison, interval sweep, exports, notes and responsive layouts")
}
;(async () => {
  const browser = await (process.env.WEBKIT ? webkit : chromium).launch()
  try {
    await tests(browser)
  } finally {
    await browser.close()
  }
})().catch((error) => {
  console.error(error)
  process.exitCode = 1
})
