# An unbounded gap between sum and difference rainbow numbers

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** Ansaldi, Cowley, Green, Kim and Rapp conjectured that the equations $x-y=z^k$ and $x+y=z^k$ have equal rainbow numbers over prime fields. For every prime $p\geq 7$ and positive multiple $k$ of $p-1$, we show that the respective numbers are 3 and $2+\lfloor(p+1)/4\rfloor$. The difference is unbounded. Over a general cyclic group we classify the exact rainbow-free colourings of a corresponding two-valued equation. A path representation gives both a counting recurrence for each palette size and a closed formula at the extremum.

## 1. Statement and a seven-element witness

An exact $r$-colouring of a finite set $X$ is a surjection from $X$ to a fixed set of $r$ labels. A solution $(x,y,z)$ is rainbow if its three colours are pairwise distinct. We write $\mathrm{rb}(E)$ for the least positive $r$ for which every exact $r$-colouring has a rainbow solution to $E$. This number exists since no colouring is exact when $r>|X|$. Merging labels preserves the absence of rainbow solutions.

Ansaldi et al. [1] determined the difference threshold and conjectured on page 16 that replacing subtraction by addition preserves it over $\mathbf{Z}_p$ for $p$ prime and $k\geq2$.

**Theorem 1.** For any odd prime $p$, any positive multiple $k$ of $p-1$, and any nonzero $a$ in $\mathbf{Z}_p$,

$$ \mathrm{rb}(x-y=az^k)=3,\qquad \mathrm{rb}(x+y=az^k)=2+\lfloor(p+1)/4\rfloor. \qquad (1)$$

Take $p=7$, $k=6$, $a=1$. A rainbow-free sum colouring in residue order $0,\ldots,6$ is

$$ (R,R,B,R,G,R,B). $$

When $z\neq0$, the equation forces $x+y=1$ and the two colours agree. When $z=0$, every opposite pair either agrees or includes red. The difference threshold is 3 by the next argument. These values disprove the conjecture.

## 2. The role of the exceptional argument

For $n\geq3$ define $P$ on the cyclic group $\mathbf{Z}_n$ by $P(0)=0$ and $P(z)=1$ elsewhere. Consider

$$ E_-:\ x-y=P(z),\qquad E_+:\ x+y=P(z). \qquad (2)$$

For an odd prime and exponent as in Theorem 1, Fermat’s little theorem gives $z^k=P(z)$. We first work with (2), where no primality assumption is needed.

**Lemma 2.** In any exact rainbow-free colouring with at least three colours for either equation (2), we have $c(1)=c(0)$. Moreover the endpoints of each pair with difference 1, respectively sum 1, have the same colour.

**Proof.** If $c(1)\neq c(0)$, take an element $z$ of a third colour. This $z$ is nonzero and $(1,0,z)$ is rainbow. Consequently every colour occurs at a nonzero argument, since even $c(0)$ occurs at 1. For any pair of differently coloured endpoints with the stated difference or sum, take a nonzero $z$ of a third colour again.

**Difference equation.** By Lemma 2 all consecutive residues would agree, forcing a constant colouring. An exact two-colouring always exists and cannot contain a rainbow triple. Thus $\mathrm{rb}(E_-)=3$.

**Sum equation.** Lemma 2 gives the reflection symmetry in the first part of (3). The second part is precisely the restriction at $z=0$. Together they characterize exact rainbow-free colourings with at least three colours.

$$ c(1-x)=c(x),\qquad |\{c(x),c(-x),c(0)\}|\leq 2. \qquad (3)$$

The first reflection identifies pairs. The second relates different pairs but allows the distinguished colour $R=c(0)$ to separate them. This extra freedom is responsible for the larger threshold.

## 3. The path and its sharp colour bound

Set $m=\lfloor(n-1)/2\rfloor$. For a residue $x$ write $[x]$ for its representative between $0$ and $n-1$. Define

$$ I(x)=\min\{[-x],[x-1]\},\qquad 0\leq I(x)\leq m. \qquad (4)$$

The two entries sum to $n-1$ and interchange under $x\mapsto1-x$. For every $0\leq i\leq m$ the fibre of $i$ consists of $-i$ and $i+1$, possibly equal. Thus any colouring satisfying the first identity of (3) has a unique representation $c(x)=w_{I(x)}$ by a word of length $m+1$.

**Lemma 3.** An exact colouring with at least three colours is rainbow-free for $E_+$ precisely when it arises this way from a word using every label and satisfying the rule

$$ |\{w_i,w_{i+1},w_0\}|\leq2\qquad (0\leq i<m). \qquad (5)$$

**Proof.** Each edge $i,i+1$ comes from the opposite pair $i+1,-(i+1)$. Conversely $I(x)$ and $I(-x)$ differ by at most one. For $x\neq0$, put $t=[x]$. The indices are $\min(n-t,t-1)$ and $\min(t,n-1-t)$. For $x=0$ they coincide. This proves both directions of (5). Every index is attained, so surjectivity is preserved.

**Threshold.** Group the positive indices into $(1,2),(3,4),\ldots$, allowing a final singleton. Each group supplies at most one colour other than $w_0$. Conversely take the initial colour at every even index and a different new colour at every odd index. The maximum number of labels is therefore

$$ q=1+\lceil m/2\rceil=1+\lfloor(n+1)/4\rfloor. \qquad (6)$$

The construction satisfies (3) even for $q=2$. Since $q+1\geq3$, Lemma 3 supplies the upper bound, and merging labels gives examples at every smaller positive size. Hence $\mathrm{rb}(E_+)=q+1$.

## 4. Counting all exact rainbow-free colourings

Let $A_m(r)$ and $B_m(r)$ count words satisfying (5) and using every label from a fixed set of size $r$, according as $w_m=w_0$ or $w_m\neq w_0$. The initial conditions are $A_0(1)=1$ and all other entries at $m=0$ zero. Both columns at $r=0$ are identically zero.

**Theorem 4.** For $r\geq1$ the following recurrence holds.

$$ A_{m+1}(r)=A_m(r)+B_m(r), \qquad (7)$$

$$ B_{m+1}(r)=(r-1)A_m(r)+B_m(r)+rA_m(r-1). \qquad (8)$$

For $r\geq3$, the exact rainbow-free colourings of $E_+$ number $A_m(r)+B_m(r)$.

**Proof.** Append $w_0$ to any word still using every label to obtain (7). For (8), consider the last label, distinct from $w_0$. If it occurred earlier and the preceding word ended at $w_0$, any of $r-1$ choices works. If the preceding word ended away from $w_0$, the label must repeat the previous one. The remaining case is a newly introduced label. Its predecessor must be $w_0$, and deleting the final position leaves a word using the other $r-1$ labels. Choosing the missing label gives the last factor $r$. These operations are reversible. Lemma 3 transfers the count to the cyclic group.

**Extremal count.** With $q$ as in (6) and $n\geq7$, the number of exact rainbow-free $q$-colourings is $q!$ for odd $m$ and $(m+1)q!$ for even $m$. To see this, at $m=2j$ the top pair of counts is

$$ (A_{2j}(j+1),B_{2j}(j+1))=((j+1)!,2j(j+1)!). $$

This starts at $(1,0)$. Entries above the bound (6) vanish. Substitution into (7)–(8) gives at $m=2j+1$ the pair $(0,(j+2)!)$ for $j+2$ labels. The next step uses $A_{2j+1}(j+1)=(2j+1)(j+1)!$ and recovers the even formula with $j$ increased by one.

## 5. Affine changes and formal verification

For a unit $a$ and arbitrary $b$ in $\mathbf{Z}_n$, use the same bijection $t\mapsto at+b$ for all three variables. Equations (2) become

$$ x-y=aP(z-b),\qquad x+y=2b+aP(z-b). \qquad (9)$$

Indeed $P(at)=P(t)$. Pulling colours back by the bijection preserves both exactness and rainbow solutions, so all thresholds and counts carry over. Taking $n=p$, $b=0$ and applying Fermat’s theorem proves Theorem 1. For any nonnegative integer $M$, take a prime $p\geq4M+7$ and $k=p-1$. The gap then exceeds $M$.

For $k=p-1$ the following values illustrate (1) and the extremal count. Labels are distinguished.

| Prime $p$ | Sum threshold | Extremal colourings |
|---|---|---|
| 7 | 4 | 6 |
| 11 | 5 | 24 |
| 13 | 5 | 168 |
| 17 | 6 | 1080 |
| 19 | 7 | 720 |

**Formal verification.** The proposition `Rainbow.conjecture` uses the equations directly over `ZMod p`. The definition `rb` minimizes over positive integers, using surjective maps to `Fin r`. The declarations `refutation`, `power_numbers` and `unbounded` address the journal claim. The path bijection is `liftWord_bijective`. The three disjoint cases in (8) are encoded by `branch`, with `totals_correct` justifying the computation. The extremal result is `extremal_power`.

### Reference

[1] K. Ansaldi, G. Cowley, E. Green, K. Kim and J. Rapp. [Rainbow-Free Colorings and Rainbow Numbers for x-y=z^k](https://math.colgate.edu/~integers/y105/y105.pdf#page=16). INTEGERS 24 (2024), A105, pp. 1–16. [DOI 10.5281/zenodo.14339876](https://doi.org/10.5281/zenodo.14339876).

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
