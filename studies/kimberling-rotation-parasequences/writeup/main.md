# Greedy parasequences for rotations and quadratic bounds for coverage

> Technical note for the Lean formalization. The main statement is [`Para.kimberling`](../lean/Kimberling.lean). This study has not undergone journal peer review.

**Result.** We prove the conjecture in Kimberling’s Example 22 under the greedy rule that generates his displayed terms. For every real rotation parameter the successive left and right extensions use each positive integer exactly once. For the square root of two the integer $m$ occurs within radius $28m(m+2)+3$ of the center. A combinatorial argument with two injections and an explicit Pell grid gives this bound. The same criterion proves the coprime conjecture in Example 21. We also resolve an inconsistency in the printed definition by treating its literal reading separately.

## 1   Two readings of a parasequence

For a real $\alpha$ let $z(i)=\{i\alpha\}$ denote fractional part. The selector in [1, Example 22] is $\lfloor z(i)+z(j)\rfloor$ with $\alpha=\sqrt{2}$. Its zeros define the symmetric compatibility relation

$$R(i,j)\quad\Longleftrightarrow\quad z(i)+z(j)<1. \qquad (1)$$

Start with a single 1. Extend on the left by the least unused positive compatible with the left endpoint. Then extend on the right, excluding the newly used term as well. Continue alternating. This is the rule indicated by the program’s selection and membership tests in [1, p. 9] and checked against the displayed terms on p. 10.

The distinction matters. On p. 8 the paper defines mex as the least positive outside a set. Its Definition 16 applies mex directly to the set of compatible entries and supplies no exclusion for used terms. Thus the literal next entry is the least positive incompatible with the endpoint. At $\sqrt{2}$ the pair $(1,1)$ is compatible and $(1,2)$ is incompatible. Both sides therefore alternate $1,2,1,2,\ldots$ from the center, omitting 3. The printed example begins with neighbors 3 and 5, ruling out that reading. The positive theorem below concerns the displayed example. Both conclusions are formalized.

## 2   A general coverage criterion

Let $r_0=1$ and list the extensions in order of selection. Thus $r_{2k-1}$ is the left entry at distance $k>0$ and $r_{2k}$ the right entry. At index $i>0$ the parent is $r_{\max(0,i-2)}$. The rule takes the minimum eligible value absent from the previous entries. For a relation with arbitrarily large neighbors at each positive vertex this recurrence exists uniquely, by the well ordering of the positives and induction on $i$.

**Lemma 1.** Fix $1\leq m\leq M$. Suppose there are $m+1$ distinct positive candidates $u\leq M$, each compatible with $m$, satisfying the following implication for every edge.

$$R(x,y)\ \Longrightarrow\ R(y,u)\ \mathrm{or}\ R(x,u)\ \mathrm{or}\ R(x,m). \qquad (2)$$

Then $r_i=m$ for some $i<2M+6$.

**Proof.** Put $P=2M+4$ and suppose $m$ absent for all $i<P+2$. If every candidate has appeared at a position $a<P$, each such position has a child $a+2$ where $m$ was eligible. These $m+1$ distinct children carry distinct values in $[1,m]$, impossible. Fix a candidate $u$ still absent at time $P$.

For $3\leq i<P$ apply (2) to $y=r_{i-2}$ and its parent $x$. If $R(y,u)$ holds, minimality gives $r_i\leq u$. In the other two cases either $u$ or $m$ was eligible when $y$ was chosen. Thus $r_i\leq M$ or $r_{i-2}\leq M$.

Assign to $i$ the label $r_i$ if it is at most $M$, and the label $M+r_{i-2}$ otherwise. The two ranges are disjoint. Within each, distinct indices have distinct labels because no value is repeated. This injects $P-3=2M+1$ indices into $2M$ labels, a contradiction.

The proof uses the two-step parent map in both injections. It tolerates candidates that have been selected very early. The first injection ensures that one candidate survives long enough for the second argument.

## 3   Coverage for every rotation

**Theorem 2.** For every real $\alpha$, the greedy extension with relation (1) exists and the list $r$ is a permutation of the positive integers.

**Proof.** For any $\varepsilon>0$ and any integer $B\geq0$ there is $u>B$ with $z(u)<\varepsilon$. Here is a direct argument including rational rotations. Set $\beta=(B+1)\alpha$ and $\delta=\min(1,\varepsilon)$. Divide the unit interval into $N$ equal half-open parts with $N>1/\delta$. Two of $\{i\beta\}$ for $0\leq i\leq N$ fall in one part. Take their indices $i<j$.

If $\{j\beta\}\geq\{i\beta\}$, their difference is the fractional part of $(j-i)\beta$ and is less than $\delta$. Otherwise let $v=\{i\beta\}-\{j\beta\}$ and $k=\lfloor1/v\rfloor$. Then $0<v<\delta$, $k\geq1$, and

$$0\leq1-kv<v,\qquad \{k(j-i)\beta\}=1-kv.$$

In either case multiply the resulting positive index by $B+1$. This proves the assertion and gives arbitrarily large compatible neighbors of each vertex.

Fix $m>0$ and take any $m+1$ distinct positive $u$ with $z(u)<1-z(m)$. If $R(x,y)$ holds but $R(y,u)$ fails, then

$$z(x)<1-z(y)\leq z(u)<1-z(m).$$

This implies $R(x,m)$ and proves (2). Lemma 1 with $M$ bounding $m$ and these candidates finishes the proof.

**Corollary 3.** With compatibility defined by coprimality the same permutation property holds [1, Example 21]. Indeed, arbitrarily large primes supply neighbors. For each $m$ use distinct primes $u>m$ as candidates. A prime cannot divide both endpoints of a coprime edge, so one of the first two alternatives of (2) holds.

## 4   An explicit grid for the square root of two

Now set $\alpha=\sqrt{2}$. For $m\geq1$ let $d=\lfloor m\alpha\rfloor+1$. The positive integer $d^2-2m^2$ is at least one. As $d+m\alpha\leq4m$ we obtain

$$1-z(m)=d-m\alpha\geq\frac{1}{4m}. \qquad (3)$$

For each $A\geq1$ choose positive Pell data satisfying

$$p^2+1=2q^2,\qquad A\leq q\leq7A.$$

Start at $(1,1)$ and apply $(p,q)\mapsto(3p+4q,2p+3q)$. This preserves the equation and increases $q$ by a factor less than seven since $p<2q$. Stop at the first $q\geq A$.

For $0\leq j<q$ put $u_j=q-(pj\bmod q)$, using $q$ for residue zero. Then $1\leq u_j\leq q$ and $pu_j\equiv j\pmod{q}$ by the Pell equation. Write $pu_j=j+qe_j$ for an integer $e_j$. Since $q(q\alpha-p)=q/(q\alpha+p)<1$, we have

$$q(u_j\alpha-e_j)=j+(q\alpha-p)u_j\in[j,j+1).$$

This places $u_j\alpha-e_j$ in the unit interval and proves $qz(u_j)\in[j,j+1)$. The points are distinct.

**Theorem 4.** In Example 22 each $m>0$ occurs within radius $28m(m+2)+3$.

Choose $A=4m(m+2)$. For $j=0,\ldots,m$,

$$z(u_j)<\frac{m+1}{q}<\frac{1}{4m}\leq1-z(m).$$

Lemma 1 applies with $M=q$. Hence $i<2q+6$ and the distance from the center is at most $q+3\leq28m(m+2)+3$. No optimality of the constant or exponent is asserted.

## 5   Verification and source comparison

The formalization separates the original formula, the greedy interpretation, and the arithmetic argument. `Para.Run` requires the parent edge, positivity, distinctness and the minimum among eligible unused values. `Para.well_defined` constructs the sequence and proves uniqueness. `Para.Run.grow` checks both sides. `Para.Literal` encodes the mex equations as printed, while `Para.kimberling` includes the counterexample and the quantitative greedy result.

The following table records the two sides for the rotation $\sqrt{2}$. The middle entry 1 has distance zero. The last left entry extends one place beyond the displayed left fragment in [1].

| Distance | Left | Right |
|---|---|---|
| $1,2,3,4,5$ | $3,4,8,6,13$ | $5,2,10,9,15$ |
| $6,7,8,9,10$ | $11,17,7,29,12$ | $16,20,18,22,14$ |

The theorem `Para.printed` checks all first 21 entries in selection order. To avoid approximating real floors by floating point, use $239/169<\sqrt{2}<577/408$. For $1\leq n\leq60$ the product error is smaller than the gap in (3), so $\lfloor n\sqrt{2}\rfloor=\lfloor577n/408\rfloor$. Compatibility for indices up to thirty is equivalent to additivity of these floors. A finite certificate checks each chosen value and all smaller alternatives.

The main generalizations are `Para.all_rotations` and `Para.example21`. The formalization uses Mathlib [2]. A separate integer-square-root program checks the displayed fragments and 240 grids. No prior resolution was located in the public sources examined. That search cannot establish priority.

### References

[1] C. Kimberling, [Self-Containing Sequences, Fractal Sequences, Selection Functions, and Parasequences](https://cs.uwaterloo.ca/journals/JIS/VOL25/Kimberling/kimber16.pdf#page=8), Journal of Integer Sequences 25 (2022), Article 22.2.1, pp. 8–10.

[2] Mathlib contributors, [Mathlib for Lean 4.37.1](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).
