# The maximum size of a length-six ternary single-edit-correcting code

Let a word belong to `{0,1,2}⁶`. An insertion, a deletion or a substitution of one symbol costs one unit. Write `E₃(6,3)` for the largest number of words whose pairwise Levenshtein distances are at least three. **Then `E₃(6,3) = 35`.** The Lean theorem proves both the existence of a code of size 35 and a size bound on every valid code. [Formal statement](Lean/Exact.lean)

## Lower bound

The first supplied code consists of the length-six words in Abraham Yeung's size-39 variable-length code. A second code was obtained by searching for an extension of a 13-word first-symbol section. Computing the edit distance by dynamic programming on every pair gives the following distributions. Each row sums to 595, the number of unordered pairs in a 35-word code. [Yeung's construction](https://abrahamyeung.com/edit-codes/codes/editvar3_n6_d3_size39.txt) · [First code](local_seed35.txt) · [Second code](prefix35.txt)

| Code | Distance 3 | Distance 4 | Distance 5 | Distance 6 |
|---|---:|---:|---:|---:|
| First | 268 | 221 | 80 | 26 |
| Second | 270 | 207 | 97 | 21 |

## Upper bound

It suffices to exclude codes of size 36 because every larger code contains a 36-word subcode. Two equal-length words are incompatible if they differ in at most two positions or if deleting one symbol from each produces the same word. These are exactly the ways for distinct equal-length words to have edit distance less than three. This gives a compatibility graph on all 729 six-letter words. A valid code is a clique.

### First-symbol sections

Deleting a common first symbol preserves edit distance. Indeed, the edit-distance recurrence for two strings `ax` and `ay` takes the minimum of `d(x,y)`, `1+d(x,ay)` and `1+d(ax,y)`. The triangle inequality bounds each of the last two quantities below by `d(x,y)`. A section of six-letter words beginning with a fixed symbol therefore yields a five-letter code.

The independent CPU search first enumerates four-letter codes, whose maximum size is seven. It constructs five-letter codes by partitioning them by first symbol and combining compatible four-letter sections. For each five-letter code of size 13, 14 or 15, it prefixes every word with 0 and searches the remaining two first-symbol groups for an extension to a code of size 36. The simultaneous interchange of symbols 1 and 2 preserves both the edit metric and the distinguished symbol 0. Deduplicating by this interchange gives the counts below. A size-16 section cannot exist, so larger sections are excluded by taking a subset. [Enumeration and extension search](prefix.cpp)

| Section size | Labeled five-letter codes | Representatives | Extensions to size 36 |
|---:|---:|---:|---:|
| 13 | 821,520 | 410,768 | 0 |
| 14 | 5,628 | 2,814 | 0 |
| 15 | 78 | 39 | 0 |
| 16 | 0 | 0 | 0 |

Thus a hypothetical 36-word code has exactly 12 words beginning with each symbol. Reversing every word preserves distances, so exactly 12 words also end with each symbol.

### Endpoint matrices

Let `mᵢⱼ` count words beginning with `i` and ending with `j`. Every row and column sum equals 12. Removing the common first and last symbols inside a cell gives a four-letter code, so each entry is at most seven. The average of the nine entries is four. The largest entry must therefore be 4, 5, 6 or 7.

The four entries of the upper-left two-by-two block determine the entire matrix. Generate all such matrices, discarding entries outside the permitted range. Simultaneous alphabet permutation in all words and reversal of all words respectively induce a simultaneous relabeling of rows and columns and a transposition. Representatives under these operations suffice, even for codes with no symmetry. [Matrix enumeration and cell completion](symmetry_balanced.cpp)

| Largest cell | Labeled matrices | Representatives | Completions |
|---:|---:|---:|---:|
| 4 | 1 | 1 | 0 |
| 5 | 54 | 15 | 0 |
| 6 | 351 | 64 | 0 |
| 7 | 810 | 108 | 0 |

For each representative, the CPU search fills every cell with a compatible set of four-letter interiors of the required cardinality, checking compatibility across cells after restoring both endpoints. All 188 representatives are exhausted. This excludes every 36-word code and proves the upper bound. Running `python verify_full.py --workers 4` rebuilds both CPU searches and checks the counts above. [Verification script](verify_full.py)

## Lean verification

The formal proof combines the section exclusions with a separately certified matrix search. The 123 Lean matrix jobs split some representatives into smaller cases and use previously proved bounds to remove others. A CUDA program generated search trees for 107 outstanding jobs. Lean reconstructs the candidates, checks that every branch covers all allowed children, and checks why every leaf fails. The certificates can be replayed on a CPU. The finite checks use Lean's `native_decide` and its compiler trust assumptions. [Matrix coverage](Lean/EditCode/MatrixJobs.lean) · [Certificate checker](Lean/EditCode/GPUCertificate.lean) · [Combination of the two upper-bound arguments](Lean/EditCode/GlobalExactPair.lean)
