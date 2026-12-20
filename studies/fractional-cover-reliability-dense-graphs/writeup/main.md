# Dense counterexamples for fractional vertex cover reliability

*Technical note accompanying the Lean formalization.*

**Result.** Brown and coauthors [1] conjectured that the lexicographic graph uniquely maximizes fractional vertex cover reliability for fixed order and size. We show that no connected graph can be optimal for all parameter values when the number $t$ of missing edges satisfies $3\leq t\leq n-2$. Two explicit points in the interior of the probability region suffice to rule out every candidate.

At the first point the missing edges of an optimal graph form a star. At the second point every optimal graph has an independent triple. For $t=3$ these conditions determine both optimal graphs up to isomorphism.

The obstruction first appears in our family at five vertices and seven edges. For this pair, passing from the lexicographic graph to its competitor increases reliability by $1/1024$ at $p=1/4,q=1/2$.

**Example.** On vertices 1 through 5, the lexicographic graph omits $34,35,45$, a triangle. Its competitor omits $23,24,25$, three edges at one vertex. Each remaining pair is an edge.

## 1. Reliability and the conjecture

Give each vertex of a finite simple graph $G$ a weight of $1$, $1/2$ or $0$, independently, with probabilities $p$, $q$ and $r=1-p-q$, respectively. Here $p,q,r\geq0$. Write $F_G(p,q)$ for the probability that the weights at the ends of each edge sum to at least one. In the terminology of [1, pp. 158–159], a most optimal graph must maximize this probability simultaneously for every admissible pair.

Order the pairs $ij$, $1\leq i<j\leq n$, first by $i$ and then by $j$. Their first $m$ members are the edges of $L(n,m)$. Conjecture 2 of [1, p. 171] proposes this graph as the unique most optimal connected graph of order $n$ and size $m\geq n-1$. At $p=1/2,q=0$, reliability is the number of independent sets divided by $2^n$. The classical extremal result for this number favors the lexicographic graph [2].

**Theorem 1.** Suppose

$$3\leq t\leq n-2,\qquad m=\binom{n}{2}-t.\qquad (1)$$

There is no connected graph on $n$ vertices and $m$ edges maximizing reliability at both of the following points.

$$A=(\epsilon,1/2),\qquad B=((1-\epsilon)/2,\epsilon),\qquad \epsilon=\frac{1}{4\cdot12^n}.\qquad (2)$$

Both points have $p,q,r>0$. Conditions (1) imply $n\geq5$ and $m\geq n-1$, placing the entire family in the feasible range of the conjecture.

## 2. What the two points detect

Double the labels to $0,1,2$. An assignment is valid if adjacent labels sum to at least two. For an assignment with $a$ twos, $b$ ones and $c$ zeros, its probability is $p^a q^b r^c$. In particular there are at most $3^n$ summands in the reliability. We use

$$0<\epsilon\leq 1/4,\qquad 3^n\epsilon<(1/4)^n.\qquad (3)$$

Indeed, (2) gives $3^n\epsilon=(1/4)^n/4$. Any $\epsilon$ satisfying (3) works. At $A$, all assignments without a zero are valid, giving a common contribution. We compare the remaining terms.

**Lemma 2.** A graph of strictly smaller minimum degree has strictly higher reliability at $A$, for fixed order.

Suppose $H$ has a vertex $x$ of degree $d$ and all degrees in $G$ exceed $d$. A zero vertex forces all of its neighbors to receive label two. Thus the total probability of valid assignments containing a zero in $G$ is at most $3^n\epsilon^{d+1}$.

In $H$, put zero at $x$, two at all neighbors of $x$ and one elsewhere. This assignment is valid. Both $q$ and $r$ at $A$ are at least $1/4$. The probability of this single assignment is at least

$$\epsilon^d(1/4)^{n-d}\geq\epsilon^d(1/4)^n>3^n\epsilon^{d+1}.$$

This proves the strict comparison. The contribution common to all graphs may be much larger than the difference we have detected.

## 3. Counting independent sets

Let $i(G)$ count all independent sets, including the empty set. At $B$ the probabilities of labels zero and two coincide. Write their common value as $s=(1-\epsilon)/2\geq1/4$.

**Lemma 3.** If $i(G)<i(H)$ for two graphs of the same order, then $F_G(B)<F_H(B)$.

A valid assignment using only zero and two is obtained uniquely by choosing the set of zeros to be independent. All such assignments have probability $s^n$. Every assignment containing a one has probability at most $\epsilon$. Consequently

$$i(G)s^n\leq F_G(B)\leq i(G)s^n+3^n\epsilon<(i(G)+1)s^n.$$

One extra independent set suffices, since the term on the right is at most $i(H)s^n$. This proves the lemma.

For a graph of order $n$ with $t$ missing edges, the independent sets of size at most two consist of the empty set, all $n$ singletons and all $t$ missing pairs. Thus

$$i(G)=1+n+t\quad\Longleftrightarrow\quad \alpha(G)\leq2,\qquad (4)$$

where $\alpha(G)$ denotes the largest size of an independent set. An independent triple corresponds to a triangle in the complement. If there is a larger independent set, any three of its vertices also form an independent triple.

## 4. Incompatible optimizers

Under (1), form $H$ by deleting $t$ edges of $K_n$ at a common center. Its minimum degree is $n-1-t$. A vertex untouched by these deletions is universal, so $H$ is connected. Any graph of the same order and size has at least this minimum degree. To attain it, one vertex must belong to every missing pair.

All graphs attaining this minimum degree are isomorphic. Match the centers, match the $t$ vertices joined to them by missing pairs, and then match the remaining vertices. This bijection also transports valid assignments and preserves their probabilities. Lemma 2 proves that these graphs are exactly the maximizers at $A$.

Now delete $t-1$ edges at one center and a further edge between two of the affected vertices. The center and these two vertices are independent. This graph has a universal vertex and is connected. Lemma 3 and (4) show that every maximizer at $B$ must have an independent triple.

The three missing pairs of an independent triple have no common endpoint. This excludes every maximizer at $A$ and proves Theorem 1.

**Corollary 4.** When $t=3$, the unique maximizer at $B$, up to isomorphism, is $K_n$ with a triangle removed. In this case the independent triple accounts for all three missing pairs.

For any $t$ in (1), the last three pairs in lexicographic order form a triangle on the last three vertices. Hence $L(n,m)$ loses strictly to $H$ at $A$. This disproves optimality itself, including when competitors are restricted to connected graphs.

## 5. A five-vertex calculation

For an independent illustration take $n=5,m=7$ and abbreviate $L=L(5,7)$. In the complement of $L$ the three edges are $34,35,45$. In the complement of $H$ take $23,24,25$, as in the opening example. Both graphs have vertex 1 universal.

With $r=1-p-q$, direct enumeration gives

$$F_L(p,q)-F_H(p,q)=p^2r^3+3p^2qr^2-pq^3r.\qquad (5)$$

To check (5), any pair involving a zero and another vertex of label zero or one must be a missing edge. Three zeros are possible only in $L$, on the triangle. Two zeros and a one must also occupy the triangle, with three choices for the one. A zero and three ones are possible only in $H$, with zero at the center of the missing star.

All other contributions cancel. For one zero and two ones, each complement has three choices of two missing edges meeting at the zero. One zero and a single label one give six orientations in either complement, and two zeros alone give three unordered pairs. A single zero and no ones has five possible positions. Assignments without zeros work in both graphs.

| $(p,q)$ | $F_L$ | $F_H$ |
|---|---|---|
| $(1/4,1/2)$ | $282/1024$ | $283/1024$ |
| $(1/3,1/3)$ | $53/243$ | $50/243$ |

These comparisons use different parameter pairs from (2). They follow from (5) and can also be verified by enumerating all $3^5$ assignments.

## 6. Formal verification and scope

The Lean model uses Mathlib simple graphs [3] on arbitrary finite vertex types. `prob` sums independent assignment probabilities and `Best` quantifies over every competitor and all admissible parameters. `First` uses increasing pairs of zero-based labels. Shifting both coordinates by one gives the ordering in [1].

| Lean theorem | Content | Section |
|---|---|---|
| `loses` | Minimum degree test | 2 |
| `fewer` | Independent set test | 3 |
| `bestFirst` | All maximizers at $A$ | 4 |
| `alternatives` | Both classes when $t=3$ | 4 |
| `Five.counter` | Five vertices at (2) | 5 |

`FRel.impossible` proves Theorem 1. `FRel.refute` negates Conjecture 2. Section 5’s polynomial and table are separate exact calculations checked by [`example.py`](../scripts/example.py). The script also enumerates all 120 labeled graphs of order five and size seven.

The estimates use exact real arithmetic. They apply to the full interval (1). No classification of optimal graphs outside that interval is asserted here.

For verification commands see the [study README](../README.md). The separate [`example.py`](../scripts/example.py) program uses NetworkX. The [proof guide](proof-guide.md) outlines the argument.

### References

[1] D. Brown, C. Clawson, A. Erey, R. Garcia, C. Green, D. Hein and S. Powell. Fractional Vertex Cover Reliability of Graphs. J. Combin. Math. Combin. Comput. 122 (2024), 157–172. [DOI](https://doi.org/10.61091/jcmcc122-13) · [Conjecture 2](https://combinatorialpress.com/article/jcmcc/Volume%20122/fractional-vertex-cover-reliability-of-graphs.pdf#page=15).

[2] J. Cutler and A. J. Radcliffe. Extremal Problems for Independent Set Enumeration. Electron. J. Combin. 18 (2011), P169. [DOI](https://doi.org/10.37236/656).

[3] The Mathlib Community. SimpleGraph, Mathlib for Lean 4. [Source](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Combinatorics/SimpleGraph/Finite.lean).
