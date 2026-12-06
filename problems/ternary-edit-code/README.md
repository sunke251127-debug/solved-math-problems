# The maximum ternary single-edit-correcting code of length six

**English** · [简体中文](README.zh-CN.md)

**Theorem.** Among subsets of $\{0,1,2\}^6$ with pairwise Levenshtein distance at least 3, the maximum cardinality is **35**. Each insertion, deletion, or substitution of one symbol costs one. The Lean declaration `EditCode.maximum_thirty_five` proves both the existence of a 35-word code and the upper bound for every valid code. [Metric and code definition](Lean/EditCode/Model.lean) · [Final theorem](Lean/Exact.lean)

## Reproduce the result on a CPU

To reproduce the published version, start with a fresh checkout. The CPU commands below use Python 3.9 or newer. Use `python3` on systems where that is the interpreter name. The exhaustive command also requires `g++` on your PATH with C++17 support.

```sh
git clone --depth 1 --branch v0.5.0 https://github.com/sunke251127-debug/solved-math-problems.git
cd solved-math-problems/problems/ternary-edit-code
python verify_full.py --witness-only
python verify_full.py --workers 4
```

The witness check computes all 595 distances in each of two explicit codes. The exhaustive check rebuilds two C++ programs in a temporary directory and exhausts the cases for a putative 36-word code. It needs neither the certificate download nor a Lean installation. A successful run ends with `All cases passed. E_3(6,3) = 35.` [CPU verifier](verify_full.py) · [First-symbol search](prefix.cpp) · [Endpoint-matrix search](symmetry_balanced.cpp)

## Rebuild the formal proof

Install Lean via [elan](https://github.com/leanprover/elan) and use Python 3.11 or newer. The project pins Lean 4.28.0 and uses its standard library. From the problem directory run

```sh
cd Lean
python gpu/install_certificates.py
python reproduce.py
```

The installer downloads the 467,735,888-byte release archive and checks its SHA-256 before extraction. For offline replay, download the same ZIP once, transfer it, and pass its local path to `python gpu/install_certificates.py /path/to/archive.zip`. Its SHA-256 is `bbd592fd0c5171eecbad4efb4feeaee5a5b9cb87ad9a0b0029ed80ef7957ffde`. Allow several hours for a cold formal build. Preserve the local `.lake` directory to reuse completed modules when restarting. [Certificate archive](https://github.com/sunke251127-debug/solved-math-problems/releases/download/v0.5.0/ternary-edit6-matrix-certificates-v1.zip) · [Replay entry point](Lean/reproduce.py)

The final audit imports `Exact` and prints the type and axiom dependencies of `EditCode.maximum_thirty_five`. The expected axioms are `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`, and `Lean.trustCompiler`. The last two arise from Lean's native evaluation of finite checks. The CUDA program proposes search trees. Lean reconstructs the candidate sets, verifies every required child and checks that the entire tree was consumed. [Certificate checker](Lean/EditCode/GPUCertificate.lean) · [Connection to the code bound](Lean/EditCode/GPUReplay.lean)

## Why the search proves the upper bound

The proof notes give the complete census of first-symbol sections and matrix orbits. [Proof with enumeration counts](proof.en.md)

1. **Build the lower bound.** The first witness consists of the 35 length-six words in Abraham Yeung's published 39-word variable-length code. The second came from the search included here. At distances 3, 4, 5 and 6 the pair counts are respectively (268, 221, 80, 26) and (270, 207, 97, 21). [First witness](local_seed35.txt) · [Yeung's original data](https://abrahamyeung.com/edit-codes/codes/editvar3_n6_d3_size39.txt) · [Second witness](prefix35.txt)
2. **Reduce to balanced endpoints.** Any larger code would contain 36 words. Split those words by first symbol. Removing a common first symbol preserves edit distance. The possible five-symbol sections and their completions rule out a first-symbol group of size 13 or greater. For example, the enumeration yields 821,520 labelled five-symbol codes of size 13. The three groups must therefore each contain 12 words. Reversing all words gives the same conclusion for the last symbols. [Formal proof for the two large groups](Lean/Double13Replay/Pair.lean)
3. **Exclude the balanced case.** Record the first and last symbols in a $3\times3$ matrix. All row and column sums are 12. Within one cell, removing the two fixed endpoints leaves a four-symbol code, so a cell contains at most seven words. The 1,216 candidate matrices have 188 orbits under simultaneous symbol permutation and reversal. The independent CPU search exhausts these orbits. The Lean proof uses reductions and splits the uniform case into anchored jobs. Together its 123 matrix jobs establish `MatrixReplay.noBalanced36`. [Formal matrix reduction](Lean/EditCode/MatrixJobs.lean)

The verification began with 16 matrix jobs already checked. The remaining 107 contributed 1,322,212,545 search-tree nodes. The archive also contains a separate run of J054 as a control, giving 108 certificate directories. To inspect the search for one job on an A100 with CUDA 12.8, run the following in `Lean/gpu`. [CUDA source](Lean/gpu/matrix_gpu.cu) · [Finite input](Lean/gpu/jobs.txt)

```sh
nvcc -std=c++17 -O3 -arch=sm_80 matrix_gpu.cu -o matrix_gpu
./matrix_gpu jobs.txt J057 J057.bin
```

Sheridan Houghten's published table lists 35–36 for this parameter pair. [Table of fixed-length ternary edit codes](https://www.cosc.brocku.ca/~shoughten/ternaryedit.html)

The GitHub workflow runs the independent CPU exhaustion, checks both witnesses in Lean, and replays J057. For the complete formal build, select **Run workflow** and enable **Rebuild the complete Lean theorem and audit its axioms**. Locally, `python reproduce.py --smoke` performs the shorter Lean check. [GitHub Actions](https://github.com/sunke251127-debug/solved-math-problems/actions/workflows/ternary-edit-code.yml)
