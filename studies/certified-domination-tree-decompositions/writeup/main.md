# Certified domination and number-preserving tree decompositions

*Technical note accompanying the Lean formalization.*

**Result.** Miotk conjectured an equality criterion for domination and certified domination in terms of the components of a spanning forest. For every positive integer $k$ we construct a tree of order $7k+6$ with a unique minimal decomposition, all of whose components have the prescribed shapes, yet certification costs $k$ extra vertices. We prove an exact repair on every nontrivial tree. The allowed decomposition must exist and preserve the ordinary domination number. The proof uses a local exchange at a branching vertex and an injection from a canonical set into any dominating set.

## 1. Definitions

All graphs are finite and simple. A set $D$ dominates $G$ if each vertex outside $D$ has a neighbour in $D$. It is certified if it dominates and each member has either zero or at least two neighbours outside $D$. The two minima are $\gamma(G)$ and $\gamma_{\rm cer}(G)$ respectively.

A $DD_2$ pair consists of $D$ and its complement, where $D$ dominates and each member of $D$ has at least two neighbours outside $D$. Thus $D$ is certified. A graph admitting such a pair is a $DD_2$ graph. Minimality always means that no proper spanning subgraph has the property. For a tree $T$ we call a minimal spanning $DD_2$ subgraph a decomposition of $T$. It is necessarily a forest.

## 2. The conjecture and its correction

Use the convention in [1, p. 29]. The corona of a graph attaches one or more leaves to each original vertex, allowing different counts at different vertices. Subdivision inserts one new vertex in every edge. In the decomposition of [2], recalled in [1, p. 34], the components are stars with at least two leaves or subdivisions of corona trees. Call a forest **good** when each component is of one of these three forms.

**Star.** A centre has at least two neighbours, all leaves.

**One centre.** At a centre there is a positive number of two-edge arms. This is a subdivided corona of a single vertex.

**Two centres.** Two vertices are joined by a two-edge path, and each has a positive number of two-edge arms. This is a subdivided corona of a single edge.

Miotk [1, Theorem 2.2] treated connected minimal $DD_2$ graphs. Conjecture 4.1 in the same article proposes that equality on a tree is equivalent to the component condition above. We give an example with a unique decomposition, so requiring the condition for every decomposition leads to the same obstruction.

**Theorem 1.** For any tree $T$ with at least two vertices,

$$ \gamma(T)=\gamma_{\rm cer}(T) $$

holds exactly when $T$ has a good decomposition $F$ such that $\gamma(F)=\gamma(T)$. In particular the existence of a good decomposition is necessary. Section 3 shows why preservation of the minimum matters.

## 3. A unique decomposition

For $t\geq1$ and $r\geq2$, construct $T_{t,r}$ at a vertex $o$ by attaching $t$ paths $o,p_i,q_i$ and $r$ paths $o,a_j,b_j,s_j$. Give each $s_j$ two further leaves $u_j,v_j$. All indicated vertices except the common $o$ are distinct. Every noncentral vertex has a single predecessor, so this is a tree of order $1+2t+5r$.

For each $j$ delete the edge $b_js_j$. For example, when $t=2$ and $r=3$ this removes three edges and leaves four components.

Let $F$ be the forest obtained by these deletions. Its components are a one-centre component with $t+r$ arms and $r$ stars with two leaves. The vertices $p_i,a_j,s_j$ form the first set of a $DD_2$ pair in $F$.

In any spanning $DD_2$ subgraph of $T_{t,r}$, the leaf edges are compulsory. Their supports $p_i,s_j$ must belong to the first set and $o$ must lie outside, since $p_i$ needs both neighbours outside. Each $b_j$ is excluded by its neighbour $s_j$ and its degree at most two. Now $a_j$ would have no neighbour in the first set if it were omitted. Its two edges are therefore forced as well. This forces all edges of $F$, proving uniqueness of the minimal decomposition.

## 4. Two exact minima

**Theorem 2.** The family of Section 3 satisfies

$$ \gamma(T_{t,r})=t+r+1,\qquad \gamma(F)=t+2r, $$

$$ \gamma_{\rm cer}(T_{t,r})=\min\{t+2r,1+2t+r\}. $$

**Proof.** A dominating set needs at least one vertex of each pair $\{p_i,q_i\}$ and each pair $\{s_j,u_j\}$. If it omits $o$, domination of $a_j$ requires an additional choice from each $\{a_j,b_j\}$. Hence its size is at least $t+r+1$. Taking $o$, all $p_i$ and all $s_j$ attains this value. In $F$ the $t+r$ outer arm edges and the $r$ stars force at least $t+2r$ choices by domination of leaves. The filled vertices attain this bound, even with certification in the original tree.

If a certified set contains a leaf then it must contain the support, since exactly one neighbour outside is forbidden. If it omits a leaf it still contains the support by domination. Thus whenever $o$ is chosen, every $p_i$ is chosen and so is $q_i$. This costs at least $1+2t+r$ vertices, attained by taking $o$, all $p_i,q_i$ and all $s_j$. The centre sees $r\geq2$ outside neighbours. The case omitting $o$ has already been covered. This proves the formulas.

Consequently the extra cost is $\min\{t,r-1\}$. Taking $t=k$ and $r=k+1$ gives the claimed gap $k$ on $7k+6$ vertices. Even a spanning $DD_2$ forest specified just by the component types in [2] must equal $F$. Retaining $b_js_j$ gives a leaf support of degree three adjacent to a nonleaf, impossible in a star or a subdivided graph.

## 5. A local description of good forests

Colour a set $D$ red and its complement blue. A tip at a red vertex means an adjacent leaf. Consider the following three rules.

**(i)** All edges cross the colour classes. Blue vertices have positive degree and red vertices have degree at least two.

**(ii)** A red vertex with a nonleaf neighbour has degree two.

**(iii)** Every blue vertex is incident to at most one red vertex without a tip.

**Lemma 3.** A forest is good precisely when it has such a colouring. For this colouring $D$ has size $\gamma(F)$, and $F$ is minimal $DD_2$.

**Proof.** In a star colour the centre red. In the other two types colour each inserted vertex red. All three rules hold. The same colouring can be recovered by selecting vertices with a leaf neighbour and also vertices none of whose neighbours has a leaf neighbour.

Conversely, a red vertex surrounded by leaves forms the centre of a star component. Start otherwise with an incident blue nonleaf $c$. Every neighbour of $c$ has degree two by (ii). Its other neighbour is a leaf, except for at most one such red vertex by (iii). With no exception we have the one-centre type. If an exception occurs it leads to a second blue nonleaf $d$. Every other red neighbour of $d$ has a leaf as its remaining neighbour. Both $c$ and $d$ have at least one arm since both have degree at least two. These lists exhaust the component, as they already give every neighbour of every listed vertex. This is exactly the two-centre type.

## 6. Optimality and pruning

To see optimality in Lemma 3, let $E$ be any dominating set. Map each red vertex belonging to $E$ to itself. For any remaining red vertex with a tip, map it to an adjacent leaf, necessarily in $E$. For each remaining red vertex without a tip choose any neighbour in $E$. This map is injective. The first kind of image is red, an image leaf has only one neighbour, and (iii) prevents the last kind of collision. Thus $\gamma(F)=|D|$ by (i).

In a spanning $DD_2$ subgraph the red vertices with tips are forced. A blue vertex could enter the first set only if it had two neighbours outside that set. Rule (iii) excludes this. By domination every red vertex must now enter the first set. Leaf edges are forced and so are both edges of each two-valent red vertex. By (ii) these are all the edges. This proves minimality and finishes Lemma 3.

For the sufficiency in Theorem 1, take a good forest preserving the minimum. Its red set is a first set of a $DD_2$ pair. Adding edges preserves such a pair. Hence it remains certified in $T$, with the required size.

For necessity, let $D$ be a minimum certified set of $T$ with $|D|=\gamma(T)$. No member has zero outside neighbours. Otherwise one could remove it, since it has a neighbour in $D$ and serves no vertex outside. Keep only edges crossing between $D$ and its complement, then delete as many further edges as possible subject to preserving this pair. The resulting spanning forest satisfies (i). Its domination number remains $|D|$, as deletion cannot lower a domination number. A red vertex of degree at least three could lose an edge to any blue nonleaf without spoiling the pair. This gives (ii).

## 7. An exchange and the relation to earlier work

Suppose rule (iii) fails at a blue vertex $y$. Let $x,z$ be two of its red neighbours without tips. Replace them in $D$ by $y$. The two removed vertices are dominated by $y$. Consider any other blue vertex $w$ adjacent to $x$ or $z$. As neither has a tip, $w$ has at least two red neighbours. It cannot be adjacent to both $x$ and $z$, since then $x,y,z,w$ would form a four-cycle. Thus $w$ retains a red neighbour. All other vertices are still dominated. The new set has size $|D|-1$, a contradiction.

Rule (iii) follows. Lemma 3 supplies a good minimal decomposition, and pruning preserved the minimum. This completes the proof of Theorem 1.

The general equality question has earlier treatments [3,4]. Cabrera-Martínez [4] gives a constructive characterization of trees with equality. Our specific claims concern Miotk’s proposed decomposition test, its failure by an unbounded amount, and the exact preservation condition. We make no claim of priority for characterizing equality in general. For [4] we could check the public abstract, submission history and references only. Its recorded submission of February 2025 predates [1].

Gałązka and Wdowicka [5] study individual subdivided coronas. Our trees have degree-three supports with two leaf neighbours and thus lie outside that family. The dissertation [6] reproduces both the conjecture and the spanning-forest observation. A search by title, DOI, author, certified domination, $DD_2$, decomposition, and related public proof records through 19 December 2026 yielded no earlier resolution of Conjecture 4.1. This search does not establish priority.

## 8. Formal and computational checks

In Lean `Certified.refuted` proves failure with a unique minimal spanning subgraph under both existential and universal readings. `Certified.corrected` proves Theorem 1 using Mathlib’s tree predicate. The definitions in `Journal.lean` explicitly include the zero-outside case for certified domination.

An independent program enumerated unlabelled trees through order 13, examined all feasible colourings and crossing-edge subsets, and recognized components by rooted tree isomorphism. It verified Theorem 1 in that range. The first column lists orders, the second counts trees admitting a good decomposition, and the last counts those failing the conjectured equality.

| Order | Good | Failures |
|---|---|---|
| $10$ | $57$ | $0$ |
| $11$ | $121$ | $0$ |
| $12$ | $274$ | $1$ |
| $13$ | $620$ | $2$ |

A separate rooted-tree dynamic program agrees with direct minimization over all vertex subsets through order 11 and verifies both minima for 576 members of the family.

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### References

[1] M. Miotk, [On a class of graphs with equal domination and certified domination numbers](https://www.dmlett.com/archive/v16/DML25_v16_pp29-34.pdf#page=6), Discrete Mathematics Letters 16 (2025), 29–34. DOI 10.47443/dml.2025.085.

[2] M. Miotk, J. Topp and P. Żyliński, [Disjoint dominating and 2-dominating sets in graphs](https://doi.org/10.1016/j.disopt.2019.100553), Discrete Optimization 35 (2020), 100553.

[3] M. Dettlaff et al., [Graphs with equal domination and certified domination numbers](https://doi.org/10.7494/OpMath.2019.39.6.815), Opuscula Mathematica 39 (2019), 815–827.

[4] A. Cabrera-Martínez, [Trees with equal domination and certified domination numbers](https://doi.org/10.1007/s13226-025-00907-1), Indian Journal of Pure and Applied Mathematics, online 9 December 2025.

[5] M. Gałązka and H. Wdowicka, [Minimum certified dominating sets in subdivided corona graphs](https://arxiv.org/abs/2612.01611), arXiv:2612.01611 (2026).

[6] M. Miotk, [Certified Domination in Graphs: Structural Properties and Applications](https://bip.ug.edu.pl/sites/default/files/postepowania_naukowe/120299/praca/rozprawa_miotk.pdf#page=82), doctoral dissertation, University of Gdańsk (2026), pp. 82, 87.
