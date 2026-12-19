# Ronova paper · 2026-12-19 revision

| Edition | Manuscript | Printable version | Contribution register |
|---|---|---|---|
| English | [Proof and references](../proof.en.md) | [PDF](ronova.pdf) | [Fibonacci results](../../../CONTRIBUTIONS.md#section-fib) |
| 简体中文 | [定理、证明与文献](../main-theorem.md) | [PDF](ronova.zh-CN.pdf) | [Fibonacci 结果对照](../../../CONTRIBUTIONS.zh-CN.md#section-fib) |

The two manuscripts organize the proof differently. Both distinguish the earlier ordinary result, the fixed-column calculation and the strict bound for every finite word length. Both record the role of OpenAI Codex in the work. Ronova is the project's name for the theorem. The [v0.3.4 release](https://github.com/sunke251127-debug/solved-math-problems/releases/tag/v0.3.4) remains a historical version.

两份稿件的证明编排不同。两者都区分了已有的普通对数凹性、固定列计算和对所有有限串长的严格下界，保留了 OpenAI Codex 参与研究的说明。Ronova 是项目自定名称。v0.3.4 仍保留为历史版本。

The [December 19 comparison](../two-run/review.md#r9) adapts the earlier forward-difference method to the sharp bound in 75 odd columns. The [check](../two-run/verify_review.py) certifies all lengths for those columns. The proof for every positive odd column is independent of this calculation. The cutoff optimum and approaching sequences use that uniform estimate, the even bound and column separation.

[12 月 19 日对照](../two-run/review.zh-CN.md#r9)将先行的前向差分方法用于 75 个奇数列的锐界。[整数核算](../two-run/verify_review.py)证明这些列的所有串长。全部正奇数列的证明不依赖这项计算。截断最优值和逼近序列由统一估计、偶数列界与列间分离推出。

## Rebuilding both PDFs

These PDFs use the [committed manuscript sources](https://github.com/sunke251127-debug/solved-math-problems/tree/3c2dfbf0aa2482b8b6c310133de4dd1841ba2560/problems/binary-pattern-log-concavity). Run the optional [renderer](render.cjs) from this directory in a Git checkout **after** committing any manuscript changes. It uses the latest commit affecting either Markdown source to resolve relative links and prints its short hash. The [print styles](paper.css) use A4. The PDFs are reading copies. The main proof tests do not require a browser or Node.js.

本目录的两个 PDF 都由上表的 Markdown 稿件生成。先提交稿件的修改，再在 Git 工作副本中从本目录运行。相对链接会指向最近一次改动任一稿件的提交。排版使用 A4，具体分页取决于浏览器和字体。数学证明的验证不依赖排版工具。

The following Bash example uses Node.js 24 and a locally installed Chromium browser. Set `PAPER_BROWSER` to its executable and install a Simplified Chinese font such as Noto Serif SC. The build used Microsoft Edge on Windows with Cambria and SimSun available. On Windows the script defaults to the standard Edge executable under Program Files (x86). The dependencies are installed outside the repository.

~~~sh
deps=$(mktemp -d)
npm install --prefix "$deps" --no-save --ignore-scripts \
  markdown-it@14.1.1 katex@0.16.27 playwright-core@1.58.2
export NODE_PATH="$deps/node_modules"
export PAPER_BROWSER="$(command -v chromium)"
node render.cjs
~~~

The renderer checks that KaTeX fonts load and that the formula and table contents fit the print width. Inspect the final pages as well. Font substitution, browser version and PDF creation timestamps can affect the output.
