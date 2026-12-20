# Expression compression and a disproof of Campbell’s conjecture

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** For a fixed alphabet of leaves $1,\ldots,b$ with $b\geq2$, let $C_b(n)$ be the minimum number of leaves needed to express $n$ by addition and multiplication. We prove that $C_b(n)$ exceeds $(1+\delta_b)\log_b n$ on a set of natural density one, with explicit $\delta_b>0$. For binary complexity one may take $\delta_2=1/800$. This disproves both Campbell’s conjectured analogue of Brauer’s bound and the asymptotic equivalence it was intended to imply. The proof compresses expressions close to the maximum growth rate into short prefix codes.

## 1. Two quantitative statements

Campbell [1, Definition 1] counts every occurrence of a leaf, including repetitions. For $b=2$ both 1 and 2 are available. Equal subexpressions appearing in different parts of a tree are charged separately. For integers $r\geq1$, $s\geq0$ with $(r,s)\neq(1,0)$, Conjecture 1 of [1, p. 8] proposes

$$ C_2(n)\leq (r+1)s+2^r-2 \quad\text{for}\quad 2^{rs}\leq n<2^{r(s+1)}. \qquad (1)$$

**Theorem 1.** For $r\geq800$ and $s\geq 2^r$, at most $2^{\lfloor 3rs/4\rfloor}$ integers in the indicated interval satisfy (1). In particular, each such interval contains counterexamples.

**Theorem 2.** Put $d=4$ for $b=2$ and $d=b(b+5)$ for $b>2$. For $N\geq b^{50}$, at most $N^{3/4}$ positive integers $n\leq N$ satisfy

$$ C_b(n)\leq L+\lfloor L/(100d)\rfloor,\qquad L=\lfloor\log_b n\rfloor. \qquad (2)$$

Thus $C_b(n)/\log_b n>1+1/(200d)$ on a set of natural density one. The model with only the leaf 1 has a different growth scale. Konyagin and Oganesyan [2] obtained an almost-everywhere lower bound in that model. We treat all alphabets in Campbell’s family starting at $b=2$.

## 2. A local loss and a reduced tree

Every expression with $c$ leaves has value at most $b^c$. This follows by induction, since the maxima of both children are at least 2, and for numbers at least 2 their sum is at most their product. Equality holds at powers $n=b^c$ by multiplication alone.

**Choice of exponent.** In the proof we need only that $d$ be positive and satisfy

$$ b\cdot5^d\leq 6^d,\qquad bx^d\leq b^d\quad(1\leq x<b). \qquad (3)$$

For $b=2$ check $d=4$ directly. For $d=b(b+5)$, the elementary inequality $(1+1/x)^d\geq1+d/x$ gives $bx^d\leq(x+1)^d$ for $x=5$ and for every positive $x<b$. This proves (3).

A reduced tree has either a leaf $v$ with $1\leq v\leq b$, or a binary operation $+$ or $\times$ at each node. In addition, every node has an exponent $k\geq0$ multiplying its result by $b^k$. Let $W$ be the sum of these exponents and $T$ the number of nodes. Such trees are descriptions for counting. Their node count is independent of the leaf cost in the original model.

**Lemma 3.** Given any expression of value $n$ and cost $c$, either $n=b^k$ with $k\leq c$, or there is a reduced tree of value $n$ and a nonnegative integer $j$ such that

$$ W\leq c,\qquad T+1\leq4j,\qquad b^j n^d\leq b^{cd}. \qquad (4)$$

In both cases a description exists with $T\leq4j+1$ and the other bounds unchanged. For the first case take a single leaf 1 with exponent $k$ and $j=0$.

The last inequality limits how many nodes a nearly maximal expression can require. Whenever $b^m\leq n$, it gives $j+md\leq cd$. In particular, extra cost beyond $m$ controls the size of the reduced tree.

## 3. Proof of the reduction lemma

Use induction on the expression. A leaf $b$ is a pure power. For any other leaf take its own label with exponent zero and set $j=1$. The second inequality in (3) provides (4).

**Multiplication.** If a child is in the pure power case, absorb its exponent into the root exponent of the other description. When both children are pure powers the product remains one. Otherwise, if neither child is in the pure power case, form a product node of exponent zero and add their parameters $j_1,j_2$. The size bound follows from

$$ T+1=(T_1+1)+(T_2+1)\leq 4(j_1+j_2). $$

The last inequalities of (4) multiply, and the exponent sums add. This explains the extra unit on the left of the size inequality.

**Addition.** Order the child values as $x\geq y$. If $x=y=1$, use a single leaf 2. If $x=y=2$, use the product case since $2+2=2\cdot2$. For $x\geq3$ and $y\geq2$ we have $6(x+y)\leq5xy$. By (3),

$$ b(x+y)^d\leq (xy)^d. \qquad (5)$$

Thus the product of the two child bounds pays for $j=j_1+j_2+1$. Use the weaker descriptions $T_i\leq4j_i+1$ available in either case of the induction hypothesis. A single addition node of exponent zero gives

$$ T+1=2+T_1+T_2\leq4(j_1+j_2+1). $$

It remains to consider $y=1$ and $x\geq2$. Use a single leaf 1 of exponent zero for the smaller child. Since $6(x+1)\leq5xb$, equation (3) gives $b(x+1)^d\leq(xb)^d$. If the larger child cost $c_1$ leaves, then $c\geq c_1+1$. Hence $j=j_1+1$ works. The size estimate becomes $T+1\leq3+T_1\leq4(j_1+1)$. In every case the exponent sum remains at most the total original cost.

## 4. A prefix code and the counting bound

**Lemma 4.** The descriptions of Section 2 have a prefix code over $b$ symbols of length $\ell$ satisfying

$$ 2\ell\leq W+8T. \qquad (6)$$

**Proof.** Use the digits $0,\ldots,b-1$. Traverse the reduced tree in preorder. At a node of exponent $k$, write $\lfloor k/2\rfloor$ ones, a zero, and then the parity of $k$. Follow this by two symbols. For a leaf $v$ they are $0,v-1$. A product uses $1,0$ and a sum uses $1,1$. Each node has therefore contributed $\lfloor k/2\rfloor+4$ symbols.

The first zero terminates the unary part. The following three symbols determine the exact exponent and node label. At an internal node the decoder then reads exactly two subtrees. Induction shows that equal concatenations of a code with an arbitrary suffix force both the descriptions and the remaining suffixes to agree. Thus padding codes to any common upper length $K$ preserves injectivity. At most $b^K$ distinct values have such descriptions.

**Proof of Theorem 2.** Put $M=\lfloor\log_b N\rfloor\geq50$. For a value satisfying (2) choose an optimal expression. With $m=L$, Lemma 3 gives

$$ j\leq d(C_b(n)-L)\leq L/100,\qquad W\leq C_b(n)\leq 101L/100. $$

Combining (4) in its weaker form with (6) yields

$$ 2\ell\leq 101M/100+32M/100+8\leq 3M/2. \qquad (7)$$

The common padded length $\lfloor3M/4\rfloor$ suffices, and the count is at most $b^{\lfloor3M/4\rfloor}\leq N^{3/4}$.

The same argument works on any finite set where $n\geq b^M$ and $C_b(n)\leq M+\lfloor M/(100d)\rfloor$. Indeed, one simply uses $m=M$ in Lemma 3. This variant will apply on the entire conjectured interval.

## 5. Failure of the proposed bound and asymptotic

**Proof of Theorem 1.** Take $M=rs$. The assumptions give $s+2^r\leq2s\leq\lfloor M/400\rfloor$. Therefore every value satisfying (1) lies in the variant of Section 4 with $b=2$ and $d=4$. This proves the asserted cardinality bound. The interval has at least $2^M$ integers, strictly more than that bound.

More generally, for any $b,d$ satisfying (3), $r\geq200d$ and $s\geq\max(1,H)$ with $H$ a nonnegative integer, some $n$ in $[b^{rs},b^{r(s+1)})$ has $C_b(n)>(r+1)s+H$. The same length estimate applies because $s+H\leq2s\leq\lfloor rs/(100d)\rfloor$.

**Density.** For $L\geq200d+1$ outside (2), the inequality $100d(C_b(n)-L)>L$ implies

$$ 200d C_b(n)\geq(200d+1)(L+1)>(200d+1)\log_b n. \qquad (8)$$

Consequently the number of positive integers up to $N$ failing the ratio bound is at most $b^{200d+1}+N^{3/4}$ for $N\geq b^{50}$, a density-zero set. This rules out $C_b(n)\sim\log_b n$, including the binary prediction in [1, equation (13)]. Along the powers of $b$ the ratio is exactly one.

**Verification.** The Lean statement `Campbell.conjecture_one` uses the original half-open interval, overhead and excluded pair. The tree argument is `description`. The encoding is verified in `code_prefix` and `code_length`. The declarations `refutation` and `few_predicted` establish Theorem 1. The statements `power_saving`, `binary_density` and `alphabet_gap` prove the counting and limit results. The disproof is by counting and does not identify a particular failing integer.

### References

[1] J. M. Campbell. [A Binary Version of the Mahler–Popken Complexity Function](https://math.colgate.edu/~integers/y94/y94.pdf#page=8). INTEGERS 24 (2024), A94. [DOI 10.5281/zenodo.13992586](https://doi.org/10.5281/zenodo.13992586).

[2] S. Konyagin and K. Oganesyan. [Upper and lower estimates for integer complexity](https://arxiv.org/abs/2603.20876). arXiv:2603.20876, 2026.

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
