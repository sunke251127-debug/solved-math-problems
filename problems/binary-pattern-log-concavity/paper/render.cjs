// Optional PDF build. The Markdown files in the parent directory are the sources.
const fs = require('node:fs')
const os = require('node:os')
const path = require('node:path')
const { execFileSync } = require('node:child_process')
const { pathToFileURL } = require('node:url')
const md = require('markdown-it')({ html: true })
const katex = require('katex')
const { chromium } = require('playwright-core')

const root = path.dirname(__dirname)
const sources = ['main-theorem.md', 'proof.en.md']
const commit = execFileSync('git', ['log', '-1', '--format=%H', '--', ...sources],
  { cwd: root, encoding: 'utf8' }).trim()
const base = 'https://github.com/sunke251127-debug/solved-math-problems/blob/' +
  commit + '/problems/binary-pattern-log-concavity/'
const css = pathToFileURL(path.join(path.dirname(require.resolve('katex')), 'katex.min.css'))
const style = fs.readFileSync(path.join(__dirname, 'paper.css'), 'utf8')

function render(source, cn) {
  const equations = []
  const text = fs.readFileSync(path.join(root, source), 'utf8')
    .replace(/<\/?details>/g, '')
    .replace(/<summary>(.*?)<\/summary>/g, '\n### $1\n')
    .replace(/\$\$([\s\S]*?)\$\$|\$([^$\n]+)\$/g, (_, block, inline) => {
      const eq = katex.renderToString((block ?? inline).trim(), {
        displayMode: block !== undefined, output: 'html',
        throwOnError: true, strict: 'ignore', trust: false,
      })
      const token = 'MATHPLACE' + equations.length + 'END'
      equations.push(eq)
      return block !== undefined ? '\n\n' + token + '\n\n' : token
    })
  const html = md.render(text)
    .replace(/<p>(MATHPLACE\d+END)<\/p>/g, '$1')
    .replace(/MATHPLACE(\d+)END/g, (_, n) => equations[n])
    .replace(/href="([^"]+)"/g, (_, href) =>
      'href="' + new URL(href, base + source).href + '"')
  const title = cn ? 'Ronova 定理 · 任意截断的最优统一常数' :
    'Sharp log-concavity constants for every truncation of the binary pattern counts'
  const label = cn ? '二进制模式与对数凹性' : 'Binary patterns and log-concavity'
  return '<!doctype html><html lang="' + (cn ? 'zh-CN' : 'en') + '">' +
    '<meta charset="utf-8"><title>' + title + '</title>' +
    '<link href="' + css.href + '" rel="stylesheet"><style>' + style + '</style>' +
    '<body><main><div class="kicker"><span>' + label + '</span>' +
    '<span class="author">sunke251127-debug</span></div>' + html +
    '<div class="source">sunke251127-debug &nbsp; / &nbsp; ' +
    '<a href="' + base + source + '">' + source + ' @ ' + commit.slice(0, 10) +
    '</a> &nbsp; / &nbsp; 2026-12-19</div></main></body></html>'
}

async function typeset(browser, folder, source) {
  const cn = source === sources[0]
  const target = cn ? 'ronova.zh-CN.pdf' : 'ronova.pdf'
  const temp = path.join(folder, target + '.html')
  fs.writeFileSync(temp, render(source, cn))
  const page = await browser.newPage()
  await page.emulateMedia({ media: 'print' })
  await page.goto(pathToFileURL(temp).href)
  await page.evaluate(async () => {
    await document.fonts.ready
    if (![...document.fonts].some(f => f.family === 'KaTeX_Main' && f.status === 'loaded'))
      throw Error('KaTeX fonts did not load')
    // Keep punctuation with the final unbreakable part of each inline formula.
    for (const eq of document.querySelectorAll('.katex')) {
      const next = eq.nextSibling
      if (next?.nodeType !== Node.TEXT_NODE || !/^[,，.。]/.test(next.data)) continue
      const last = eq.querySelector('.katex-html > .base:last-child')
      if (last) {
        last.append(next.data[0])
        next.deleteData(0, 1)
      }
    }
    for (const d of document.querySelectorAll('.katex-display')) {
      const formula = d.querySelector('.katex')
      const ratio = d.clientWidth / formula.scrollWidth
      if (ratio < 1) formula.style.zoom = Math.min(1, ratio * 0.97)
    }
    const rect = document.querySelector('main').getBoundingClientRect()
    const overflow = [...document.querySelectorAll('.katex-html, code, td, th')].filter(el => {
      const r = el.getBoundingClientRect()
      return r.left < rect.left - 2 || r.right > rect.right + 2
    })
    if (overflow.length) throw Error('Text outside page: ' +
      overflow.map(e => e.textContent.slice(0, 90)).join(' / '))
  })
  const footer = '<div style="width:100%;margin:0 21mm;font:8pt Arial;color:#526571;' +
    'border-top:1px solid #c4cecc;padding-top:6px;display:flex;justify-content:space-between">' +
    '<span>RONOVA &nbsp; / &nbsp; 2026-12-19</span><span>' +
    '<span class="pageNumber"></span> &nbsp; / &nbsp; <span class="totalPages"></span>' +
    '</span></div>'
  await page.pdf({
    path: path.join(__dirname, target), format: 'A4', printBackground: true,
    displayHeaderFooter: true, headerTemplate: '<span></span>', footerTemplate: footer,
    margin: { top: '18mm', bottom: '21mm', left: '21mm', right: '21mm' },
  })
  await page.close()
  console.log(target, source, commit)
}

async function main() {
  const executablePath = process.env.PAPER_BROWSER ||
    'C:\\Program Files (x86)\\Microsoft\\Edge\\Application\\msedge.exe'
  const browser = await chromium.launch({ executablePath, headless: true })
  const folder = fs.mkdtempSync(path.join(os.tmpdir(), 'ronova-paper-'))
  try {
    for (const source of sources) await typeset(browser, folder, source)
  } finally {
    await browser.close()
    for (const file of ['ronova.zh-CN.pdf.html', 'ronova.pdf.html']) {
      fs.rmSync(path.join(folder, file), { force: true })
    }
    fs.rmdirSync(folder)
  }
}

main().catch(err => { console.error(err); process.exitCode = 1 })
