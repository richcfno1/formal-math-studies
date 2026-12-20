# Lucas gaps for negative prefixes in base phi

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** We prove Dekking’s conjecture on the positions of prescribed initial digits after the radix point. A conjugate coordinate singles out one half of a quadratic lattice. The traces of its points give a Beatty sequence and, in two cases, an extra initial value. This accounts for all three gap words and determines every shift. The proof includes finite expansion and uniqueness, and has been checked in Lean.

## 1. Statement and digit convention

Write $\phi=(1+\sqrt{5})/2$, $\tau=1/\phi$, $\psi=-\tau$. Use the finite representation $N=\sum_j d_j\phi^j$ with binary digits and no adjacent ones. For an admissible nonempty word $w=w_1\ldots w_m$, define

$$ R_w=\{N\geq 2:(d_{-1},\ldots,d_{-m})=w\}. \qquad (1)$$

Here admissible means having no factor 11. The negative digits continue with zeros when the finite expansion ends. In [1, pp. 26-27], Proposition 3(a) starts the sequence for 0 at 2, omitting 1. Part (d) gives the same occurrences for 01 and 010, including 2, 3 and 4, whose negative parts end at 01. These tests select (1). Section 6 also treats the domain starting at 1.

Let $L_0=2$, $L_1=1$ and $L_{j+2}=L_{j+1}+L_j$. On letters $a,b$, let $F$ be the fixed word of $a\mapsto ab,\ b\mapsto a$, and put $G=bF$, $H=aF$. The relevant families consist of increasing integer sequences, with any first term, whose successive gaps read $F,G,H$ respectively.

**Theorem 1.** Set $k=m+w_m$. There is a sequence $C$ with one of these three gap words on $a=L_{k+2}$ and $b=L_{k+1}$. If $w_1=1$, then $R_w=C-1$. If $w_1=0$, then $R_w$ is the disjoint union of $C-1,C,C+1$. Here a sequence denotes its range and addition translates every entry.

Thus the theorem prescribes consecutive Lucas numbers and a common family for all three components. Section 4 gives $C$ explicitly.

## 2. Finite expansions in two real coordinates

For $x=p+q\phi$ with $p,q\in\mathbb{Z}$ write $x'=p+q\psi$. This is well defined by irrationality. Conjugation preserves sums and products, and $x+x'=2p+q$ is integral. For $0\leq x<1$ one necessarily has

$$ x=q\phi-\lfloor q\phi\rfloor,\qquad x'=q\psi-\lfloor q\phi\rfloor . \qquad (2)$$

If $q>0$, then $x'\leq-\phi$. If $q<0$, then $x'\geq\phi^2$. Indeed the floor is at least 1 in the former case and at most $-2$ in the latter. Also, $x=0$ exactly when $q=0$.

**Lemma 2.** A ring element $X\geq0$ has a finite admissible expansion on the nonnegative powers precisely when $-1<X'<\phi$. Its units digit is zero precisely when also $X'<\tau$.

Read this part from low to high powers. Prepending 0 or 10 sends a shorter value $Z$ to $\phi Z$ or $1+\phi^2 Z$. Starting at zero, both operations preserve the stated window on conjugates. The first lands below $\tau$ and the second above it. Every finite admissible string is covered since an implicit leading zero can follow a terminal one.

Conversely, for a point in the window with $X>0$, (2) implies $X\geq1$. The case $X'=\tau$ would force $X=-\phi$. Below $\tau$ replace $X$ by $\tau X$, and above it by $\tau^2(X-1)$. The new conjugates $-\phi X'$ and $\phi^2(X'-1)$ respectively lie in the window. Both replacements decrease $X$ by at least $1/3$, giving the desired finite expansion.

**Lemma 3.** Every ring point $0\leq x<1$ has a finite admissible expansion on negative powers. Read a digit $d=\mathbf{1}_{x\geq\tau}$ and replace $x$ by $\phi x-d$. This stays in $[0,1)$ and forces a zero after a one. To see termination at zero, write $y=x'$. For $x>0$ we have $|y|\geq\phi$. On reading 0, its magnitude becomes $\tau|y|$. On reading 10 it becomes at most $\tau^2|y|+\tau$. Either change reduces it by at least $1/3$. Conversely every finite tail gives a ring element. Its digits obey this same test, since finite admissible tails have value less than 1, and those starting with zero have value less than $\tau$.

## 3. The trace determines the integers

Write $x$ for the entire fractional tail in base $\phi$, $y=x'$ and $T=x+y$. This is a decomposition at the radix point, so the head $X=N-x$ need not be an ordinary integer.

**Lemma 4.** For a ring point $x\in[0,1)$, the integers $N\geq2$ having tail $x$ are absent if $y\leq0$. If $y>0$, they consist of $T-1$ and, when $x<\tau$, also $T,T+1$.

Indeed Lemma 2 requires $-1<N-y<\phi$, implying $y>0$. When $x\geq\tau$, a leading one of the tail requires a zero units digit of the head, hence $N-y<\tau$. Substitute $N-y=(N-T)+x$ in these tests. Since $N-T$ is integral, the only possibilities are exactly the offsets asserted. Conversely $y>0$ entails $x>0$ and $y\geq\phi^2$. Thus $T\geq3$ and the candidate heads are nonnegative. They satisfy the tests and combine with Lemma 3 to give admissible expansions.

**Coverage.** The pair $(x,y)=(\tau^2,\phi^2)$ has trace 3 and supplies the first triple, starting at 2. For $x<\tau$ pass to the pair $(x+1-\tau,y+1+\phi)$, and for $x\geq\tau$ pass to $(x-\tau,y+\phi)$. In each case the coordinates are conjugate with $0\leq x_{\rm new}<1$ and $y_{\rm new}>0$. The trace rises by 3 and 1 respectively. Lemma 4 therefore supplies every successive integer.

**Uniqueness.** Suppose two tails $x<z$ work for the same $N$. Write $\delta=z-x$, $u=z'-x'$. The two head windows give $|u|<\phi^2$, so (2) implies $u\leq-\phi$. Hence $N-z'\geq N-x'+\phi>\tau$, forcing $z<\tau$. Now $0<\phi\delta<1$, yet its conjugate $\psi u$ lies strictly between 0 and $\phi^2$, contradicting (2). At $N=1$ the tail is necessarily zero, since the admissible expansion with head 1 and tail zero works and the same uniqueness argument applies.

The problem has now reduced to listing traces of ring points in a prefix interval with positive conjugate. The condition at the radix point has already selected the number of translates.

## 4. Endpoints and the formula for the centres

For a given admissible word, define

$$ P=\sum_{j=1}^m w_j\tau^j,\qquad S=P'=\sum_{j=1}^m w_j(-\phi)^j,\qquad A=P+S. $$

The tails starting with $w$ form the interval

$$ x=P+\tau^k t,\qquad 0\leq t<1,\qquad k=m+w_m. \qquad (3)$$

This interval describes real greedy digits before restricting to ring points. An initial 0 maps the remaining interval by $t\mapsto\tau t$, and an initial 10 by $t\mapsto\tau+\tau^2t$. A final 1 forces the subsequent zero, explaining the extra place in $k$. These same cases give

$$ |S|\leq\phi^k-1. \qquad (4)$$

Indeed prepending a zero multiplies the previous bound by $\phi$. For 10 with remaining width $j$ use $\phi+\phi^2(\phi^j-1)=\phi^{j+2}-1$. A single final 1 has magnitude $\phi=\phi^2-1$.

Since $\tau$ is a unit, (3) gives a ring point exactly when $t$ is one. Put $u=t'$, so $y=S+(-\phi)^k u$. At $t=0$ this is positive exactly for $S>0$. For other points (2) and (4) show that positivity selects precisely $q=-v$ for even $k$ and $q=v$ for odd $k$, with $v=1,2,\ldots$ in (2) for $t$.

**Explicit formula.** List the following values for $v=1,2,\ldots$, prepending $A$ exactly if $S>0$. The resulting list is $C$.

$$ B_v=A+L_{k-1}v+L_k(\lfloor v\phi\rfloor+\mathbf{1}_{k\ {\rm even}}). \qquad (5)$$

To verify this, the traces of $\tau^k$ and $\tau^k\phi$ are $(-1)^k L_k$ and $(-1)^{k-1}L_{k-1}$, by the Lucas recurrence on $\phi,\psi$. Take the trace in (3), using (2) for $t$ and $\lfloor-v\phi\rfloor=-\lfloor v\phi\rfloor-1$. This gives (5). Every point in (3) shares the same first digit, so Lemma 4 takes exactly the indicated translates of $C$.

## 5. Identifying the gap words

Let $u_v=\lfloor v\phi\rfloor$ for $v\geq1$. The increment $u_{v+1}-u_v$ is 2 or 1. Label it $a$ or $b$ respectively to obtain a word $f$ indexed from 1. We verify directly that $f=F$.

Under the substitution $a\mapsto ab,\ b\mapsto a$, the block contributed by letter $v$ starts at position $u_v$, since $u_1=1$ and the successive increments are the block lengths. Taking $r=v\phi-u_v$ gives

$$ \phi u_v=u_v+v-\tau r,\qquad 0<r<1. \qquad (6)$$

Thus $\lfloor\phi u_v\rfloor=u_v+v-1$ and $\lfloor\phi(u_v+1)\rfloor=u_v+v+1$. Letter $u_v$ is $a$. If letter $v$ itself is $a$, then $u_{v+1}=u_v+2$ and the first identity at $v+1$ gives $\lfloor\phi(u_v+2)\rfloor=u_v+v+2$. The next letter is then $b$, as required. This proves that $f$ is fixed. The fixed word is unique, since it begins in $a$ and hence begins in each successive substitution iterate of $a$.

Formula (5) turns the two increments into $2L_k+L_{k-1}=L_{k+2}$ and $L_k+L_{k-1}=L_{k+1}$. When the endpoint is included, its first gap is $B_1-A$, equal to $a$ for even $k$ and $b$ for odd $k$. Consequently the complete list has the following classification.

| Endpoint test | Gap word | First centre |
|---|---|---|
| $S\leq0$ | $F$ | $B_1$ |
| $S>0$, odd $k$ | $G=bF$ | $A$ |
| $S>0$, even $k$ | $H=aF$ | $A$ |

As $k\geq1$, every gap is at least $L_2=3$. The centres increase strictly and the translates by $-1,0,1$ are pairwise disjoint. This proves Theorem 1, including the order and the initial terms of every component.

## 6. Checks, variants and formal verification

The first few centres below exhibit the effect of including the left endpoint. For 1001 only the translate by $-1$ is used, so the occurrences begin at 5 and 23.

| Word | Family and gaps | First four centres |
|---|---|---|
| 0 | $F(4,3)$ | 3, 7, 10, 14 |
| 01 or 010 | $G(11,7)$ | 3, 10, 21, 28 |
| 0100 | $H(18,11)$ | 3, 21, 39, 50 |
| 1001 | $G(29,18)$ | 6, 24, 53, 71 |

**Domain starting at 1.** The only change is that the all-zero words acquire 1. For them $A=S=0$. Keep the arms $C-1,C$ and prepend 1 to $C+1$. Its first gap is $B_1$, so this arm belongs to $H$ for even $k$ and $G$ for odd $k$, with the same Lucas pair as the other two arms. This proves the alternative allowing different families in the union. Words containing 11 have empty occurrence set and cannot satisfy the alternative.

**Prior work.** The trureturing project [2] reports a Lean classification for a different predicate requiring that the last nonzero negative digit reach depth $m$. It records the two padded domains as open. For 010 the extra requirement loses 2, 3 and 4. Our proof uses the endpoint in (3) to cover exactly this type of initial occurrence. We found no earlier resolution of the padded versions in the sources checked on 19 December 2026. This search does not establish priority.

**Formal proof.** Lean 4 checks `Phi.dekking` and `Phi.positive_dekking`. Separately, exact greedy arithmetic checked the formulas for all 2,581 admissible nonempty words of length at most 14 and all $1\leq N\leq60000$.

### References

[1] F. Michel Dekking, [The Structure of Base Phi Expansions](https://math.colgate.edu/~integers/y24/y24.pdf#page=27), INTEGERS 24 (2024), A24, pp. 25-27. [DOI](https://doi.org/10.5281/zenodo.10821672). [Preprint](https://arxiv.org/abs/2305.08349).

[2] trureturing, [Classify negative base-phi prefix occurrence sequences](https://www.trureturing.org/research/base-phi-negative-prefix-trident/), release 8f61e708e239, “Missing bridges”. [Source dossier](https://github.com/the-omega-institute/trureturing/blob/dev/Problems/base-phi-negative-prefix-trident.md).

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
