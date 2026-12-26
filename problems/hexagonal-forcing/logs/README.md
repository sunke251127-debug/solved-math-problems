# Verification records

The command outputs have been normalized to UTF-8 with local Python and temporary-directory paths shortened. Timings are observations on one Windows machine. Runtimes for the slowest checks include an interruption. Relevant versions were Python 3.14.2, NetworkX 3.6.1, GCC 9.2.0, Node 24.18.0 and Lean 4.28.0.

| File | Scope |
|---|---|
| [audit.txt](audit.txt) | Output of Audit.lean for the 219 checked declarations. The build script verifies both the set of names and the allowed axioms. |
| [reproduce-full.txt](reproduce-full.txt) | Latest core and C++ tests with `reproduce.py --full`, including the full 14-cell census and both seams of the 13-cell tile. |
| [reproduce-slow.txt](reproduce-slow.txt) | Earlier `reproduce.py --slow`, including regeneration of all regional catalogues through 12 terminals. The 13-cell matching table was subsequently extended to mark a second seam. No regional catalogue uses that table. |
| [research-initial.txt](research-initial.txt) | `research.py --all` before the extra reflected-extension tests were added. Includes the complete optimal-coordinate checks through $k=12$. |
| [atlas-py.txt](atlas-py.txt) · [atlas-js.txt](atlas-js.txt) · [viewer.txt](viewer.txt) | Python catalogue validation, Node tests, and offline browser checks. |

The [offset data](../data/offset.csv) are checked separately by `code/offset.py --blocks EXE` and by the GitHub workflow. The current [Lean instructions](../formal/README.md) describe how to rebuild in an empty directory and replay the imported proof terms.
