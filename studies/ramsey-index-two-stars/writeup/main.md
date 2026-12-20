# Ramsey chains on two disjoint stars

> Technical note for the Lean formalization. The main statement is [`Galaxy.main`](../lean/Index.lean). This study has not undergone journal peer review.

**Result.** We prove Conjecture 4.1 of Chatterjee and Zhang [1] for every red-blue coloring of two disjoint stars. At one edge above a triangular number, a chain with a single star in each layer almost always exists. From length seven on, exactly six families of capacities obstruct this construction. Small changes to the last three layers suffice in all six families.

## 1   The index and the theorem

Write $T_k=\binom{k+1}{2}$ and let $G$ be a disjoint union of two nonempty stars, with $m$ edges altogether. A Ramsey chain of length $k$ has pairwise edge-disjoint monochromatic layers of sizes $1,\ldots,k$. Each layer embeds in the next as an uncolored subgraph. The maximum length for coloring $c$ is $AR_c(G)$, and its minimum over all colorings is $AR(G)$.

**Theorem 1.** Suppose $k\geq4$ and $T_k\leq m<T_{k+1}$. Then

$$AR(G)=k\ \mathrm{if}\ m>T_k,\qquad AR(G)\in\{k-1,k\}\ \mathrm{if}\ m=T_k.$$

A chain of length $k+1$ would require $T_{k+1}$ edges. For the lower bound split the edges into four bins according to color and star. A packing of the integers $1,\ldots,k$ into these capacities gives a chain of single stars.

Three spare edges suffice for such a packing. Indeed $T_j+3>4(j-1)$ for every $j\geq1$. Place layer $j$ into a bin of capacity at least $j$ and descend. This proves the lower bound $k-1$ at $m=T_k$. For $m>T_k$ discard edges down to $T_k+1$. The construction also permits empty bins and empty stars.

## 2   Descent with one spare edge

Sort the capacities as $a\leq b\leq c\leq d$ with sum $T_k+1$. Call the list exceptional if there is no single-star packing. If $d\geq k$, subtract $k$ from $d$ and sort again. The resulting list must then be exceptional at length $k-1$.

To enumerate candidates, start with no exceptions at length one. Add $k$ to any entry of a preceding exception, retaining it only if the increased entry is now largest, allowing ties. Include also the sorted lists with $d<k$. The latter are unique at each of lengths two through five and absent thereafter, by the sum condition.

At each step through seven remove the following candidates. Each displayed word assigns layers from smallest to largest to bins A, B, C and D in sorted order.

| Length | Capacities | Packing |
|---|---|---|
| 4 | 1 1 4 5 | ADDC |
| 5 | 1 2 6 7 | ABDDC |
| 5 | 2 2 5 7 | BADDC |
| 6 | 2 2 6 12 | BADDDC |
| 6 | 2 3 8 9 | CABDDC |
| 6 | 2 6 6 8 | CADDCB |
| 6 | 3 3 7 9 | BBADDC |
| 7 | 3 3 8 15 | BBADDDC |
| 7 | 3 8 8 10 | BCADDCB |
| 7 | 4 4 10 11 | BCBADDC |

The remaining lists are recorded in Section 3 by their smallest three entries. The fourth is always determined by the sum.

## 3   The six persistent exceptions

For $k=2,3,4$ the possible initial triples are respectively the first one, two and four entries of the list

$$111,\quad122,\quad222,\quad233,\quad333,\quad444.\qquad (1)$$

Here 122 denotes $(1,2,2)$. At $k=5,6$ use all six plus 226 and 338, respectively. At seven only the six listed triples remain.

For $k\geq8$ the largest bin holds $k$. If the reduced bin enters the first three positions, its reduced capacity and the other two small entries are at most four by induction. Thus both large original entries are at most $k+4$, giving $T_k+1\leq2k+16$, impossible. The same six triples persist. Conversely, the three smaller bins can receive only labels through $c$. Each triple in (1) has $a+b+c>T_c+1$, so each is genuinely exceptional.

**Uniform construction.** Relabel the largest bin A and its same-color partner B. Name the other two C and D with C no larger than D. For $k\geq7$ use this table.

| Sizes B C D | First four layers | Tail length $r$ |
|---|---|---|
| 1 1 1 | CAAA | 1 |
| 1 2 2 | CDAA | 1 |
| 2 1 2 | CDAA | 1 |
| 2 2 2 | CDAA | 2 |
| 2 3 3 | ACDA | 2 |
| 3 2 3 | ACDA | 2 |
| 3 3 3 | ACDA | 3 |
| 4 4 4 | CACD | 3 |

Send layers five through $k-r$ to A. In each of the final $r$ layers send one edge to B and all others to A. Each row leaves one edge unused. The two component sizes are nondecreasing.

## 4   The remaining lengths

For $k=4,5,6$ the following assignments cover every candidate after naming the bins as in Section 3. The capacity columns give A, B, C, D in that order. At layer $j$ a symbol such as C1 takes $j-1$ edges from C and one from D. More generally the digit gives the number taken from the named bin’s same-color partner.

| Sizes | Layers | Sizes | Layers |
|---|---|---|---|
| 8 1 1 1 | C0 A0 A0 A1 | 8 3 2 3 | A0 A0 A0 B1 D2 |
| 6 1 2 2 | A0 A0 A1 C2 | 7 3 3 3 | A0 A0 A0 B1 C2 |
| 6 2 1 2 | A0 A0 D1 A1 | 4 4 4 4 | A0 A0 C0 B0 D1 |
| 5 2 2 2 | A0 A0 A1 C2 | 19 1 1 1 | C0 A0 A0 A0 A0 A1 |
| 3 2 3 3 | A0 C0 A1 D1 | 17 1 2 2 | C0 D0 A0 A0 A0 A1 |
| 3 3 2 3 | A0 A0 B0 D1 | 17 2 1 2 | A0 D0 A0 A0 A1 A1 |
| 13 1 1 1 | C0 A0 A0 A0 A1 | 16 2 2 2 | C0 D0 A0 A0 A1 A1 |
| 11 1 2 2 | C0 D0 A0 A0 A1 | 14 2 3 3 | A0 C0 A0 D1 A1 A1 |
| 11 2 1 2 | A0 A0 D1 A1 A1 | 14 3 2 3 | A0 A0 A0 A1 D2 A2 |
| 10 2 2 2 | A0 A0 C1 A1 A1 | 13 3 3 3 | A0 A0 A0 A1 A2 C3 |
| 6 2 2 6 | A0 A0 D0 A1 D2 | 8 3 3 8 | A0 A0 A0 B1 D1 D2 |
| 6 6 2 2 | A0 A0 B1 C2 B2 | 8 8 3 3 | A0 A0 A1 B1 B2 C3 |
| 8 2 3 3 | A0 A0 A1 A1 C2 | 10 4 4 4 | A0 A0 C0 A0 D1 B2 |

For example, at capacities $6,6,2,2$ the two component sizes in order are $(1,0),(2,0),(2,1),(2,2),(3,2)$. The five layers consume $6,5,2,2$ edges, leaving a spare edge in B.

For every row, summing the assigned loads gives at most the indicated capacities. The ordered pair formed by the main load and the partner load increases coordinatewise. Therefore each layer embeds in the next, even when the named bin changes. This proves Theorem 1.

## 5   Why the packing argument gives a graph chain

**Edges and vertices.** Label every edge by its leaf. Its two endpoints are the leaf and the center given by the side map. Treat the two centers as separate from all leaf labels. These are exactly the incidences of a disjoint union of two stars. Vertex labels do not affect the possible chains.

For a layer with ordered sizes $(s,t)$, order the two centers by the assigned bins. If the next layer has ordered sizes $(u,v)$ with $s\leq u$ and $t\leq v$, map corresponding centers to each other and inject the two sets of leaves separately. This gives an injection on active endpoints preserving every unordered edge. A component of size zero needs no vertices. Any isolated vertices originally added to a subgraph can be deleted in every layer because edge images have active endpoints.

One may select actual edges backwards. Choose the last prescribed numbers of edges from the specified bins, remove them, and realize the shorter layout on the remaining edges. Thus all layers are disjoint and each has one color. Reversing the names of the centers inside just one color is permitted because the embedding is chosen anew at each step.

**The single-star threshold.** A chain using only stars is possible exactly when a packing is possible. Each nonempty single star uses one bin, giving the converse. Three spare edges are optimal for a universal single-star guarantee. For $k\geq3$ the capacities

$$2,\quad2,\quad2,\quad T_k-4$$

sum to $T_k+2$, yet the first three bins together must receive at least four edges. They can accept only layers one and two, totaling three.

## 6   Scope and proof checks

**Source.** The two conclusions of [1, Conjecture 4.1] are stated separately for triangular and nontriangular sizes. Our proof works for each coloring and therefore implies both statements for the minimum. It also covers [1, Conjecture 3.9] as a special case.

The same authors give a stronger prediction in [2, Conjecture 4.1]. At triangular sizes it specifies which value occurs according to the smaller star. We leave that extra assertion undecided here. The special case of a smaller star of size at most four was already treated in [2, Theorem 3.2].

**Formalization.** The Lean theorem `Galaxy.main` proves the conjecture in [1]. The predicate `Galaxy.Embeds` checks injections on active vertices and unordered edges. `Galaxy.Chain` enforces monochromatic, pairwise edge-disjoint layers. The definitions `Galaxy.ARc` and `Galaxy.AR` take a maximum and then a minimum. Both extrema are attained.

The exact six-list criterion is `Galaxy.exact_exception`. Theorem `Galaxy.packed_iff` relates packings to single-star chains. A separate program enumerated reachable single-star loads and verified the exceptional repairs on 59,800 sorted capacity lists through length sixteen.

A search through December 19, 2026 found no previous full resolution of [1, Conjecture 4.1]. Priority remains uncertain.

### References

[1] R. Chatterjee and P. Zhang. On Ramsey indexes of graphs. Journal of Combinatorial Mathematics and Combinatorial Computing 129 (2026), 3–16. [DOI](https://doi.org/10.61091/jcmcc129-01) · [Conjecture 4.1, p. 14](https://combinatorialpress.com/article/jcmcc/Volume%20129/on-ramsey-indexes-of-graphs.pdf#page=12).

[2] R. Chatterjee and P. Zhang. Ramsey chains in galaxies. Electronic Journal of Mathematics 10 (2025), 1–10. [DOI](https://doi.org/10.47443/ejm.2025.038) · [Conjecture 4.1, p. 8](https://shahindp.com/Electron_J_Math/v10/EJM25_v10-pp1-10.pdf#page=8).
