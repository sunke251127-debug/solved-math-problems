# Rebuilding the paper and viewer

Use the [problem directory](../) as the working directory. All graph drawings come from cell coordinates. The viewer does its graph computations in JavaScript and runs offline.

| Command | Effect |
|---|---|
| `python3 -B -X utf8 tools/atlas.py` | Read the existing viewer, decompress its blocks and compare the coordinates with the canonical files. |
| `python3 -B -X utf8 tools/atlas.py --write` | Regenerate 图册.html from the data and templates. The compressed byte stream may depend on the zlib build. |
| `node tools/check-atlas.cjs --full` | Recompute the stored small histograms and test representative entries and the boundaries of all 770 large blocks. Node 20+ is required. |
| `node tools/test-gallery.cjs` | Optional Playwright check for Chromium, with the page offline. Set PLAYWRIGHT_MODULE or CHROMIUM_BIN to use a preinstalled browser. |
| `python3 -B -X utf8 tools/typeset.py` | Read 论文.md and rebuild the PDF and SVG diagrams. This writes to output/pdf and figures. |

The HTML conversion uses the Python standard library and imports the research modules. Install NetworkX for those modules. NumPy speeds up the conversion. The offline HTML itself needs no installation.

The typesetter uses ReportLab, fontTools, Matplotlib and the graph modules. Set `FONT_DIR` to a directory containing `NotoSerifSC-VF.ttf`, `NotoSansSC-VF.ttf`, `times.ttf` and `timesbd.ttf`. The default font path is the Windows fonts directory. Font files are not bundled. The `<!--page-->` markers in the manuscript also serve as explicit page breaks. The typesetter checks for missing glyphs and overflow. No fonts, browser, rendering tools or external datasets are required for the Lean proof.
