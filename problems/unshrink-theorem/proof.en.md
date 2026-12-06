# The Unshrink Theorem for nine-path forests

The burning number $b(F)$ of a path forest is the least number of rounds needed to burn all of its vertices. Each round starts by igniting an unburned vertex, and fire from the previous round spreads one edge along each path. Path length below is counted in vertices.

**Unshrink Theorem.** Let $L$ be a nonnegative integer. Every forest $F$ on nine paths, each having at least $L$ vertices, satisfies $b(F)=\lceil\sqrt{|V(F)|}\rceil$ if and only if $L\ge78$. In Tan and Teh's notation the sharp threshold is $L_9=78$. This establishes the threshold predicted for nine paths. Their Conjecture 2.7 also asks for a classification of deficient forests below this threshold. [Tan and Teh, *A Note on Graph Burning of Path Forests*](https://doi.org/10.46298/dmtcs.12709) · [Formal theorem `Nine.unshrink_theorem`](Lean/Nine.lean)

## The reduction to odd parts

In $m$ rounds, the source ignited in round $j$ can reach at most $2(m-j)+1$ vertices. These capacities sum to $m^2$. At total order $m^2$, covering the entire forest forces every source to attain its capacity and all intervals to be disjoint. Assigning the capacities to their respective paths partitions $\{1,3,\ldots,2m-1\}$ into groups whose sums are the path orders.

Conversely, given such a partition, tile each path by successive intervals whose vertex counts are the odd parts in its group. The midpoint of an interval of length $2r+1$ serves as the source with $r$ rounds of spread remaining. Its radius-$r$ ball covers the interval. A scheduled cover yields a legal sequence: if a planned source has already burned at the beginning of its round, propagation from the earlier source covers that source's future contribution. One can ignite any remaining unburned vertex, or stop if the entire forest has burned. Lean proves this simulation in both directions. [From odd parts to a cover](Lean/Nine/PathCover.lean) · [The converse at square order](Lean/Nine/PathCapacity.lean) · [Legal ignitions](Lean/Nine/LegalFire.lean)

Thus the integer assertion to establish is that all nine prescribed sums $a_i\ge78$ adding to $m^2$ can be realized. If it failed, choose a counterexample with least $m$. Its order gives $m^2\ge9\cdot78$, hence $m\ge27$. If $a_i\ge 78+(2m-1)$, subtract the largest odd part from $a_i$. All nine targets remain at least 78 and now sum to $(m-1)^2$. Minimality gives a partition, to which we can return $2m-1$. Consequently a minimal counterexample can be sorted to satisfy

$$
78\le a_1\le\cdots\le a_9\le 2m+76,\qquad \sum_i a_i=m^2.
$$

At $m=37$, the difference $m^2-9(2m+76)$ is 19 and its increment is $2m-17>0$ thereafter. This leaves ten finite layers, $27\le m\le36$. A permutation of the sorted groups restores the targets in their original order. [Formal reduction](Lean/Nine/Reduction.lean)

## The finite certificate

Split the ordered targets into three consecutive triples $A,B,C$. Each certificate line contains two hexadecimal masks for packets $P,Q$ of odd parts, with bit $i$ representing $2i+1$. The third packet $R$ consists of the remaining parts. For a packet of total weight $s$, let $D(x,y)$ mean that two disjoint subsets have sums $x$ and $y$. Initially only $D(0,0)$ holds. Adding a weight $w$ gives

$$
D_{\rm new}(x,y)=D_{\rm old}(x,y)\lor D_{\rm old}(x-w,y)\lor D_{\rm old}(x,y-w)
$$

with negative indices false. The unassigned parts have sum $s-x-y$. This proves by induction that the table detects precisely the triples realizable by the packet. A nine-tuple is covered when **one line** realizes $A$ in $P$, $B$ in $Q$ and $C$ in $R$. The three groups from each of those packets combine to give all nine required groups. [Packet soundness](Lean/Nine/Packets.lean) · [Layer soundness](Lean/Nine/Coverage.lean)

| $m$ | Distinct sorted nine-tuples | Certificate rows |
| ---: | ---: | ---: |
| 27 | 1,845 | [280](cover-27.txt) |
| 28 | 904,956 | [5,869](cover-28.txt) |
| 29 | 24,738,265 | [18,318](cover-29.txt) |
| 30 | 163,334,059 | [34,136](cover-30.txt) |
| 31 | 388,882,334 | [44,471](cover-31.txt) |
| 32 | 389,423,593 | [38,123](cover-32.txt) |
| 33 | 169,428,167 | [20,079](cover-33.txt) |
| 34 | 29,547,867 | [6,710](cover-34.txt) |
| 35 | 1,544,620 | [1,625](cover-35.txt) |
| 36 | 7,657 | [159](cover-36.txt) |
| **Total** | **1,167,813,363** | **169,770** |

The C++ verifier enumerates the triples, tests for a common certificate row for every eligible nine-tuple, and compares each layer's count with the coefficient of $z^9q^{m^2}$ in $\prod_{v=78}^{2m+76}(1-zq^v)^{-1}$. The Lean verifier proves that its enumeration contains every eligible nine-tuple, then checks coverage using unions of bitsets for the possible third triple. Both verifiers accept all ten layers. The finite reduction therefore proves the partition assertion for every $m$. [Independent C++ verifier](verify_cover.cpp) · [Formal enumeration](Lean/Nine/Enumeration.lean) · [Lean layer theorems](Lean/Nine/Layers/)

## General orders and sharpness

For a nonsquare order $N$, take $m=\lceil\sqrt N\rceil$ and extend one path to make the total order $m^2$. A cover of the extended forest gives a cover of the original forest by projecting centers in the extension onto the old endpoint. The distances from those centers to old vertices on their path can only decrease. The legal ignition result then supplies a burning sequence of at most $m$ rounds. Since $(m-1)^2<N$, the capacity bound gives the matching lower bound on the number of rounds. [Projection and extension](Lean/Nine/PathCover.lean) · [Exact round count](Lean/Nine.lean)

The obstruction at 77 is the forest with five paths of order 77 and four of order 114. Its total order is $841=29^2$. Each odd target 77 needs an odd number of parts and cannot use just one since the largest is 57. Each even target 114 needs an even number of parts and cannot use just two since $57+55=112$. All nine targets would require at least $5\cdot3+4\cdot4=31$ parts, exceeding the 29 available. This same forest is a counterexample for every lower bound $L\le77$. [Formal sharpness proof](Lean/Nine/Sharpness.lean)

## Reproduction

Run these commands from this problem's directory. With GNU Coreutils, the first command verifies the archived certificate bytes. The C++17 program then verifies their mathematical coverage. The optional Python 3 command prints concrete groups for an example whose targets sum to $37^2$, and checks every group and every odd part before printing.

~~~sh
sha256sum -c SHA256SUMS
g++ -O3 -std=c++17 verify_cover.cpp -o verify_cover
./verify_cover
python partition.py 196 79 150 96 248 117 145 130 208
~~~

To regenerate a single layer with g++, write the result to a separate directory. The final command checks that new certificate independently. [Generator](triple_cover.cpp) · [Single-instance search](base_layers.cpp)

~~~sh
mkdir -p regenerated
g++ -O3 -std=c++17 triple_cover.cpp -o triple_cover
./triple_cover 32 234 341 regenerated/cover-32.txt
./verify_cover regenerated 32
~~~

The Lean project pins Lean 4.28.0 and mathlib v4.28.0. Each layer theorem embeds the corresponding certificate with `include_str` and evaluates the Lean checker with `native_decide`. The audit of the final result lists `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool` and `Lean.trustCompiler`. The last two dependencies express trust in compiled evaluation. The theorem that acceptance implies coverage holds for any certificate string. [Lean proof and graph statements](Lean/Nine.lean) · [Axiom audit](Lean/Audit.lean)

~~~sh
cd Lean
lake exe cache get
lake build
lake env lean Audit.lean
~~~
