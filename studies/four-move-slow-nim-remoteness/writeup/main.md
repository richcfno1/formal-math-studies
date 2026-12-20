# Critical positions and Smith remoteness in exact slow Nim

**Related counterexample.** The companion study `exact-slow-nim-critical-equality` uses fourteen piles with k = 9 and m = 10. Both examples disprove the same strict upper bound. All the proof dependencies for the present example are included here.

**Overview.** A conjecture of Gurvich, Martynov, Maximchuk and Vyalyi bounds the total size and the largest coordinate of a minimal position of fixed Smith remoteness. We disprove its strict upper bound on the total using eleven piles and four removals per move. We prove the other two bounds for all parameters. The proof of minimality uses the difference of two finite sets computed inside the Lean kernel. A separate recursion on sorted positions checks 64,934,097 choices of piles.

## 1. A critical position of total 76

In exact slow Nim, a position is a vector $x$ of $n$ nonnegative pile heights. Fix $0<k<n$. Each move removes one token from each of exactly $k$ distinct nonempty piles. A player unable to move loses. Let $R(x)$ be Smith remoteness [2]. A position is $m$-critical if $R(x)=m$ and no $y\leq x$ with $y\ne x$ has remoteness $m$. All comparisons are coordinatewise [1, p. 5].

Conjecture 1 of [1, p. 18] asserts that every such position satisfies

$$km\leq\sum_i x_i<k(m+1),\qquad \max_i x_i\leq m. \qquad (1)$$

**Theorem 1.** For $k=4$ the following position is 18-critical.

$$x^*=(1,1,1,1,5,6,8,9,10,17,17). \qquad (2)$$

Its total is $76=4(18+1)$. The strict inequality in (1) therefore fails. Adding any number of empty piles gives counterexamples for all $n\geq11$.

Theorem 1 of [1] gives a complete description for $n=k+1$, including critical positions of total $km+k-1$. Our witness lies outside that range of pile counts. Section 3 proves the two weak inequalities in (1). Sections 4–6 prove Theorem 1.

## 2. Recovering Smith’s labels from a sequence of sets

Use the game graph with edges from positions to options. In round $r$, starting with $r=0$, give the sinks in the surviving graph label $2r$ and their immediate predecessors label $2r+1$. Delete both classes before the next round [1, p. 4]. Total size strictly decreases on each edge, so every vertex receives a unique label. This label is $R$.

For a set $S$ let $P(S)$ be the positions with some move into $S$. Complements are relative to the entire position space, or to a box closed under taking options. Write $\Omega$ for that space. Define

$$F_0=\Omega,\qquad F_{d+1}=\overline{P(F_d)}. \qquad (3)$$

Put $A_0=\varnothing$, $A_{r+1}=F_{2r+1}$ and $B_r=F_{2r}$. Then $A_{r+1}=\overline{P(B_r)}$ and $B_r=\overline{P(A_r)}$. Since $A_0\subseteq A_1$, induction gives increasing $A_r$ and decreasing $B_r$. From $A_r\subseteq B_r$ we obtain $A_{r+1}\subseteq B_r$ and then $A_{r+1}\subseteq B_{r+1}$. The base case holds at zero.

**Lemma 2.** At the start of round $r$ the surviving set is $B_r\setminus A_r$. In particular,

$$\{R=2r\}=A_{r+1}\setminus A_r,\qquad \{R=2r+1\}=B_r\setminus B_{r+1}. \qquad (4)$$

**Proof.** The survival formula holds at zero. A survivor has no edge into $A_r$. It is a sink among survivors precisely when it has no edge into $B_r$, giving the first difference. A survivor has an edge to one of these sinks precisely when it has an edge into $A_{r+1}$. No member of $A_r$ has such an edge since $A_r\subseteq B_{r+1}$. This gives the second difference. Deleting the two classes leaves $B_{r+1}\setminus A_{r+1}$, as required.

**Interpretation.** Summing the disjoint differences in (4) shows that $A_r$ records all even labels below $2r$ and the complement of $B_r$ records all odd labels below $2r$. In particular $F_{19}$ contains the positions with even labels at most 18, whereas $F_{17}$ contains those with even labels at most 16. Isolating the desired rank therefore takes a single set difference after the two layers are available.

## 3. Universal bounds and the effect of truncation

**Theorem 3.** Every $m$-critical position satisfies

$$km\leq\sum_i x_i\leq km+(k-1)m,\qquad \max_i x_i\leq m. \qquad (5)$$

The replacement upper bound in (5) is not claimed sharp.

**Proof.** Every position of positive label has a child of label one less. For odd labels this is part of the deletion rule. A position of label $2r+2$ is outside $A_{r+1}$, so it has an edge into $B_r$. All its children are outside $B_{r+1}$ by membership in $A_{r+2}$. Equation (4) gives the asserted child. A path descending one label at a time reaches a terminal position after $m$ moves. This proves the lower bound for every position of label $m$.

Suppose $y\leq x$ and $\min(y_i,m)=\min(x_i,m)$ in every coordinate. At a depth strictly below $m$, matching plays give identical sets of selectable piles, since initially unequal piles still contain at least one token on both boards. Thus membership in $F_d$ agrees at the two roots for every $d\leq m$, by (3).

At depth $m$ a terminal position on the larger board is terminal on the smaller one. This gives an implication from membership in $F_1$ on the larger board to membership on the smaller one. Each return through a matched move set reverses this implication by (3). For $F_{m+1}$ it therefore goes from $x$ to $y$ when $m$ is even and from $y$ to $x$ when $m$ is odd. Together with agreement up to $m$, (4) gives $R(y)=m$ whenever $R(x)=m$, including $m=0$.

In particular one may replace $x_i$ by $\min(x_i,m)$ without changing label $m$. Criticality forces equality with this truncated vector. At the end of the descending path at most $k-1$ nonempty piles remain, each of height at most $m$. Adding back the $km$ removed tokens proves (5).

## 4. An address for every position below the witness

In the labelled box $0\leq x\leq x^*$ there are 215,550,720 vectors. Reversing all coordinates preserves every move in both directions and hence preserves $R$. In the reversed order, write the seven large caps as

$$b=(17,17,10,9,8,6,5).$$

The remaining four coordinates have cap one. Keep their sum $u$ as one digit. Given a position with this sum, any integer $j$ from zero to $u$ can be spent among those coordinates by selecting $j$ occupied piles. Every resulting unit block has sum $u-j$. The computation needs no information about their order.

Let $v_i$ be the other seven digits, with $0\leq v_i\leq b_i$. Define weights $s_0=1$ and $s_{i+1}=s_i(b_i+1)$ for $0\leq i<7$. The mixed radix address and the number of distinct addresses are

$$J(x)=\sum_{i=0}^{6}s_i v_i+s_7 u,\qquad W=5s_7=67\,359\,600. \qquad (6)$$

The interval of addresses is $[0,W-1]$. Successive division by $b_i+1$ recovers all seven digits and $u$. In particular, only the reversed witness has address $W-1$. The last digit is then 4 and forces all four unit coordinates to be 1.

**Example.** At the top, a move selecting both piles of height 17 and two unit piles lowers the address by $1+18+2s_7$. There are six pairs of unit piles to choose from, all giving the same resulting address. On the original vectors these are six distinct legal moves. The existential predecessor needs only their common bit.

We store a set of addresses in a natural number $T$, with the least significant bit indexed by zero. The all-ones mask is $U=2^W-1$. Each application of (3) can now be computed with shifts and Boolean operations.

## 5. Computing all predecessors at once

For the lower seven digits define $M_i$ as the mask whose bit at $J$ is 1 precisely when digit $i$ is positive. Starting at address zero, repeat a block of $s_i$ zero bits followed by $b_i s_i$ one bits until width $W$ is filled. This works because the digit repeats with period $s_{i+1}$. The Lean definition `tile` doubles the number of copies until there are enough, and `mask` cuts the result to the desired length.

Let $D_{i,q}(T)$ record addresses from which exactly $q$ tokens can be spent using only digits $i$ onward to reach a position in $T$. The final digit represents the unit block. With bits above the box discarded when necessary, use

$$D_{7,q}(T)=T\ll(qs_7),\qquad D_{i,0}(T)=T. \qquad (7)$$

For $i<7$ and $q>0$ use the recurrence

$$D_{i,q}(T)=D_{i+1,q}(T)\ \vee\ \left(M_i\wedge(D_{i+1,q-1}(T)\ll s_i)\right). \qquad (8)$$

Here the operations act on bits, and a left shift increases bit indices. The predecessor mask for a full move is $D_{0,4}(T)$ restricted to the first $W$ bits.

**Proof of (7)–(8).** In (7), a shift by $qs_7$ can reach the tested index exactly when the high digit is at least $q$. This agrees with the unit-pile rule. In (8), the first term skips a pile. The second spends one from it, permissible precisely on $M_i$. Subtracting its weight preserves all remaining digits there. Without that mask a borrow could create a spurious move from an empty pile. Induction on the remaining digits proves the recurrence for every labelled vector in the box, including different arrangements of the unit piles.

For example, at digit zero the pattern is one zero followed by seventeen ones. An index divisible by 18 represents a zero in this digit. Shifting by one could otherwise bring the last bit of the previous block into this empty pile’s position. The initial zero of the pattern removes exactly that contribution.

## 6. The finite equality and minimality

Start at $T_0=U$ and perform nineteen iterations of

$$T_{d+1}=U\;\mathrm{xor}\;\left(U\wedge D_{0,4}(T_d)\right). \qquad (9)$$

The entire finite assertion used in the proof is

$$T_{19}\;\mathrm{xor}\;T_{17}=2^{W-1}. \qquad (10)$$

For direct reproduction, `Engine.lean` specifies the arithmetic in (6)–(10). The equality `Slow.bitmap` in `Certificate.lean` is proved in five segments, ending at iterations 4, 8, 12, 17 and 19. An elaborator supplies candidate numerals. The Lean kernel verifies every transition from the initial mask, and `Slow.segment_spec` identifies the segments with the original iteration. A final kernel reduction checks the difference of the last two masks. The number on either side is evaluated from the seven caps and four unit piles. No external table of game outcomes is supplied to the calculation.

**Proof of Theorem 1.** By (7)–(9), induction identifies bit $J(x)$ of $T_d$ with membership of $x$ in $F_d$. Legal children always stay in the box. Since $F_{17}=A_9\subseteq A_{10}=F_{19}$, the exclusive difference in (10) consists precisely of the addresses of positions of label 18 by (4). Only the top has this label. Reversing the coordinates back proves

$$0\leq y\leq x^*\quad\Longrightarrow\quad \left(R(y)=18\ \Longleftrightarrow\ y=x^*\right). \qquad (11)$$

This proves both the asserted remoteness and its minimality. Prepending a zero pile preserves all transitions and all labels. Any smaller vector must retain that zero. Repetition proves the statement for every $n\geq11$.

**Why the full box matters.** Testing just the immediate decreases of $x^*$ would require a further argument for more distant vectors. Remoteness can increase after removing one token. For instance, for $k=2$ the position $(1,2,2,4)$ has label 3, whereas $(0,2,2,4)$ has label 4. The equality (10) covers every smaller vector directly.

## 7. An independent calculation on sorted vectors

The script `scripts/check.py` enumerates the nondecreasing vectors $y\leq x^*$, keeping their individual pile heights. Sorting a vector below the sorted cap keeps it below that cap, since for every $i$ at least $i$ entries are at most $x_i^*$ when numbering from one. Every permutation preserves moves. A sorted child is strictly earlier in lexicographic order, so a scalar recurrence suffices.

Assign zero to a position without moves. If some child has even label, take one plus the least such label. Otherwise take one plus the greatest child label. This is the sink deletion rule written in terms of children. The first case records the earliest round with a losing child. In the second case all children disappear as predecessors before the parent becomes a sink.

The computation visits 470,233 sorted vectors. It enumerates 64,934,097 choices of four positive coordinates, counting choices that become identical after sorting. The table lists all vectors of total at least 72, the lower bound for rank 18. A dash denotes a zero count. The sole vector of label 18 is listed separately.

| Total | Label 15 | Label 16 | Label 17 |
|---|---|---|---|
| 72 | 79 | 7 | 80 |
| 73 | 30 | 1 | 41 |
| 74 | — | — | 26 |
| 75 | — | — | 7 |
| 76 | — | — | — |

Of the 330 choices at $x^*$, exactly 261 lead to label 15 and 69 to label 17. Hence its label is 18. The scalar calculation finds no further vector of that label. It also checks the recurrence against explicit deletion on 30,944 small labelled inputs, counting each choice of $k$ separately. These checks provide an independent comparison with (10).

## 8. Scope and formal verification

The contradiction concerns the strict total bound in Conjecture 1 of [1]. It leaves the classification for $n=k+1$ intact. Further work on remoteness includes the cases $n=4,5$ and $k=2$ in [3] and reductions for two removals in [4]. Our example uses four removals. We make no claim that its parameters are smallest. Determining a sharp upper bound for fixed $k$ and $m$ remains a separate question.

The optional discovery program `research/discover.c` enumerates sorted eleven-tuples with all coordinates at most 17 in colexicographic order. At each tuple it stores both the remoteness and the set of labels seen anywhere below it. It found (2) after 18,415,145 tuples. The proof and the independent check use only the resulting witness.

In Lean, `Slow.exact_move` identifies the inductive move with a binary selection vector of sum $k$, added coordinatewise to the child to obtain the parent. `Slow.labelled` identifies the numerical remoteness with the label assigned by deletion. `Slow.truncate` and `Slow.bounds` prove the general estimates of Section 3.

The correspondence between (9) and the labelled game is `Slow.iteration_spec`. `Slow.unique_below` gives (11), `Slow.refute` disproves the stated conjecture and `Slow.counterexamples` formalizes the extension by empty piles. The companion archive supplies the source files, the verification logs, and both language versions of this paper. The verification script builds all eleven modules plus the audit, checks the axiom dependencies of 72 theorems and repeats kernel verification using Lean 4.37.1.

### References

[1] V. Gurvich, D. Martynov, V. Maximchuk and M. Vyalyi. [On Remoteness Functions of Exact Slow k-NIM with k + 1 Piles](https://math.colgate.edu/~integers/yg1/yg1.pdf#page=18). INTEGERS 24 (2024), #G1. Sections 1.1, 1.3 and 1.5. Conjecture 1 on p. 18.

[2] C. A. B. Smith. [Graphs and composite games](https://doi.org/10.1016/S0021-9800%2866%2980005-4). Journal of Combinatorial Theory 1 (1966), 51–81.

[3] V. Gurvich, V. Maximchuk and M. Naumova. [On remoteness functions of exact slow NIM, NIM^1 =(4,2) and NIM^1 =(5,2)](https://doi.org/10.64700/mmm.104). Modern Mathematical Methods 4 (2026), 79–84.

[4] R. Sánchez Galán and Y. Xu. [A general reduction and explicit remoteness formulas for exact slow 2-Nim](https://arxiv.org/abs/2611.27343). arXiv:2611.27343, 2026.
