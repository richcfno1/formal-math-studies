# Factors, translates and exact recurrence ideals

## 1. Problem and conventions

Narges Ghareghani, Mehdi Golafshan, Morteza Mohammad-Noori and Pouyeh Sharifani ask whether every fixed nonempty factor has an occurrence series with denominator a power of a prescribed polynomial. They also ask for a usable description of the factors of any prescribed length at least three, together with formulas or uniform recurrences. See [arXiv:2604.01488v1, Section 6, Conjecture 1 and Problem 1, p. 13](https://arxiv.org/pdf/2604.01488#page=13).

Take $k\ge2$, including the case $k=2$ treated separately in the introduction of that preprint. An integer is one letter. For $x=ki+j$ with $0\le j<k$, the substitution sends $x$ to

$$
\phi_k(x)=
\begin{cases}
[ki,x+1] & j+1<k,\\
[x+1] & j+1=k.
\end{cases}
$$

Start with $W_0=[0]$ and put $W_n=\phi_k^n([0])$. In [Iterates](../lean/Iterates.lean), `image` computes $ki$ as $x-(x\bmod k)$, and `expand` iterates the substitution on lists. These words form a strictly increasing prefix chain by `word_step` and `row_head`. Their lengths are at least $n+1$ by `word_length` in [LongFactors](../lean/LongFactors.lean). Thus every finite factor of their limit occurs in some $W_n$. The formal predicate `Appears` uses this finite witness.

For $B\ne[]$, put

$$
c_B(n)=\#\{\text{starts of } B\text{ in }W_n\},\quad
C_B(y)=\sum_{n\ge0}c_B(n)y^n,\quad D=D_k=1-\sum_{i=1}^{k-1}y^i.
$$

The definition `occ` in [Occurrences](../lean/Occurrences.lean) tests a prefix and then drops a single letter at each step. In particular $[0,1,0]$ occurs twice in $[0,1,0,1,0]$. The theorem `occ_pos` proves equivalence of positivity with Lean's contiguous sublist relation, written `<:+:`.

The variable $y$ records substitution depth. A recurrence here means a polynomial filter $Q$ for which $QC_B$ is a polynomial. If $Q(y)=\sum_{i=0}^d q_i y^i$ and $\deg(QC_B)\le L$, then

$$
\sum_{i=0}^d q_i c_B(n-i)=0 \quad(n>L),
$$

with negative indices assigned zero. All lower bounds allow signed integer coefficients. Clearing denominators gives the same lower bound over the rationals. The minimizing filter has constant coefficient one, so it computes future counts directly.

## 2. Why there are only two sources of new occurrences

Write $a+B$ for addition of $a$ to every letter of $B$. The substitution commutes with addition of $k$. Consequently, if $R(n,i)=\phi_k^n([i])$ and $0\le i<k$, then

$$
R(n+1,i)=
\begin{cases}
W_n R(n,i+1)&i+1<k,\\
k+W_n&i+1=k.
\end{cases}
$$

Juxtaposition means concatenation. These are `row_step` and `row_final`, proved from the substitution. In particular, for $n\ge k$,

$$
W_n=W_{n-1}\cdots W_{n-k+1}(k+W_{n-k}).
$$

For $0<n<k$ the unshifted blocks descend to $W_0$ and the last block is $[n]$. This structure goes back to [Ghareghani, Mohammad-Noori and Sharifani (2020)](https://doi.org/10.37236/9406). We use both letters at each boundary. The last letter of $W_j$ is $j$, every letter is at most $j$, and its first letter is zero. The following block in a join starts with a letter at most $k$.

Let $E_B(n)$ be the coefficient of $D C_B$ at $n$ minus the number of occurrences wholly inside the final shifted block, taking that last term as zero for $n<k$. A singleton ending at a low iterate is therefore included in $E_B$. For all nonempty input words, occurring or absent, [Boundary](../lean/Boundary.lean) proves

$$
E_B(n)\ge0,\qquad E_B(n)=0\ \text{if }n\ge\max B+k,\qquad
E_B\equiv0\ \text{if }\min B>k.
$$

Here is the bookkeeping in the proof. At row $i$ with $n$ steps remaining, the expression `gap` is

$$
|R(n,i)|_B-c_B(n)+[y^n]D_{k-i}C_B-\mathrm{ending}_B(i+n).
$$

Write $|V|_B$ for the number of starts in $V$. The ending term uses the original depth $i+n$. A split of the row adds exactly

$$
|XY|_B-|X|_B-|Y|_B
$$

to the gap at the next row. This quantity counts starts in $X$ that need some letters of $Y$. It is nonnegative. A crossing is impossible if either the last letter of $X$ or the first letter of $Y$ does not occur in $B$ (`occ_blocked`). Splitting from the left counts a crossing only at the first cut it crosses. The terminal gap is the count in a singleton at a low depth, or zero at the shifted row.

When $n\ge\max B+k$, every left endpoint of a cut is at least $n-k+1>\max B$. When $\min B>k$, all right endpoints are too small, as are all low singletons. These give `defect_bound` and `defect_high`. The second observation removes all but two levels of an infinite collection of generating functions.

### The two-variable identity

Normalize to $U$ with $\min U<k$, and define $C_j=C_{U+jk}$, $A=E_U$, $B'=E_{U+k}$. The polynomial $A$ has degree at most $M+k-1$ and $B'$ at most $M+2k-1$, where $M=\max U$. Both have nonnegative integer coefficients. The final shifted block cannot contain $U$, and a copy of $U+(j+1)k$ in this block corresponds exactly to a copy of $U+jk$ before translation. Thus

$$
D C_0=A,\qquad D C_1=B'+y^k C_0,\qquad D C_{j+2}=y^k C_{j+1}\quad(j\ge0).
$$

In [Tower](../lean/Tower.lean), `bivariate` states, coefficient by coefficient in $z$, the identity

$$
(D-z y^k)\sum_{j\ge0} C_j(y)z^j=A(y)+z B'(y).
$$

In particular, for $q\ge1$, `tower_formula` gives

$$
D^{q+1} C_q=y^{(q-1)k}\big(D B'+y^k A\big). \tag{1}
$$

If $U$ is absent then $A=0$ and $D^q C_q=y^{(q-1)k}B'$ (`reduced_formula`). All polynomials in these formulas can be computed using finite iterates. The lower bounds below show that one has exhausted the possible cancellations.

## 3. The factor language

Given any nonempty pattern $V$, test its membership by looking for it in $W_{\max V+k-1}$. Here is a proof that no later discovery is possible. Suppose the count vanishes at that index. By the prefix chain all earlier counts vanish too. Consequently the initial coefficients of $D C_V$ vanish through the same index. At the normalized level the support bound for $E_V$ now forces $D C_V=0$. The constant coefficient of $D$ is one, so $C_V=0$.

At a higher level $V=T+k$ we have $D C_V=E_V+y^k C_T$ with both summands coefficientwise nonnegative. The initial zeros therefore force the counts for $T$ to vanish through $\max T+k-1$. Induction on the number of shifts gives $C_T=0$ identically. The same support bound for $E_V$ finishes the induction. See `zero_down`, `tower_window` and `first_window` in [Language](../lean/Language.lean).

Only two tests per normalized pattern are needed for the entire sequence of translates. Put

$$
q=\lfloor\min V/k\rfloor,\qquad U=V-qk.
$$

In `normal_form` every subtracted quantity is bounded by the original letter and the new minimum is $\min V\bmod k$. For $q\ge1$, the series $C_q$ is nonzero exactly when $C_1$ is nonzero by the homogeneous shift law. At any prescribed length $m\ge1$ the following rule describes the language.

1. Take all length-$m$ words $U$ of nonnegative integers with $\min U<k$.
2. Include $U$ if it occurs in $W_{\max U+k-1}$.
3. Include every $U+qk$ with $q\ge1$ if $U+k$ occurs in $W_{\max U+2k-1}$.

Success at level zero forces success at level one. If the first fails and the second succeeds then $\min U=0$, since otherwise even $E_{U+k}$ vanishes. This is the exceptional branch in `exceptional`. The function `recognize` in [Main](../lean/Main.lean) performs just the test appropriate to the requested level. The cost of constructing the chosen iterate can still be exponential in the normalized maximum.

## 4. Detecting the exact denominator

For an occurring pattern $V=U+qk$ with $U$ normalized, write

$$
s=q+\mathbf 1_{\{U\text{ occurs}\}}.
$$

The ideal of all integer polynomial filters killing the tail of $C_V$ is exactly $(D^s)$. In particular the shortest order is $(k-1)s$. The same argument applies with $k$ replaced by $k+1$ in Section 6.

### 4.1 A positive numerator modulo the denominator

Say a series $F$ has a certificate at $s$ if

$$
D^s F=P+D R,\qquad P,R\in\mathbb Z[y],\quad P\ne0,\quad [y^i]P\ge0\text{ for all }i.
$$

The definition `Top` in [Minimal](../lean/Minimal.lean) uses precisely these data. At the first occurring level either $D C_0=A$ or $D C_1=B'$. The polynomial on the right is nonzero and nonnegative. If $D F'=B''+y^k F$, $B''$ is polynomial and $s\ge1$, then

$$
D^{s+1}F'=y^k P+D\big(D^{s-1}B''+y^k R\big).
$$

This propagates the certificate by one level (`top_step`). Theorems `tower_full`, `tower_reduced` and `classification` construct it at exactly the stated index. The proof still has to rule out partial cancellation by arbitrary integer filters.

### 4.2 Eventual sign over the integers

Let $v=(v_n)$ be an integer sequence with $D v$ polynomial. Set $w=k-1\ge1$. Multiplying by $1-y$ yields, beyond a sufficiently large index $a\ge w$,

$$
v_{n+1}=2v_n-v_{n-w}.
$$

If $v_n\ge0$ is at least as large as every entry of the preceding window of width $w$ then the next value is at least $v_n$. Inductively the tail stays nonnegative. Suppose no tail is nonnegative. Whenever the previous window is bounded above by an integer $H\ge0$, the current entry is strictly less than $H$, since otherwise we would have just such a record.

Choose a nonnegative initial upper bound on the finitely many terms before $a$. The window rule preserves this bound everywhere. Given a tail bounded by $H>0$, moving forward by $w$ gives a tail bounded by $H-1$. Iteration gives an eventually nonpositive tail. This proves that every such sequence eventually has one weak sign, even for $k=2$.

This arithmetic proof is `eventual_sign` in [Signs](../lean/Signs.lean). If $P$ is a nonzero nonnegative polynomial and $Pv$ is polynomial, then $v$ is polynomial too. Indeed the sufficiently late zero coefficients of $Pv$ are sums of terms all with the same weak sign. Fix any index of a positive coefficient of $P$ and conclude that all sufficiently late $v_n$ vanish. This is `positive_detects`.

### 4.3 Divisibility against every filter

Suppose $Q$ is polynomial and $QF$ polynomial, and let $s\ge1$ be a certificate index. Because $D(0)=1$ there is a unique integral formal series $v$ with $D v=Q$. Theorems `D_div` and `D_unique` construct it recursively from $(1-y)D$. Then

$$
Pv=(D^s F)v-D Rv=D^{s-1} QF-RQ
$$

is polynomial. Section 4.2 proves $v$ polynomial. Thus $Q=Dv$ and $v$ kills the tail of $D F$, which has the same certificate at index $s-1$. Inductively $D^s$ divides $Q$. Conversely every polynomial multiple of $D^s$ works by the certificate itself.

The theorem `top_exact` proves both implications. The edge coefficient of a Cauchy product of two nonzero polynomials is the product of their leading coefficients (`degree_conv`). This gives the matching order lower bound `order_bound`. Theorems `denominator` and `optimal_order` package the result for factors. A degree-zero annihilator would force an occurring factor to disappear eventually, contradicting prefix monotonicity as well.

## 5. The exact transient

A degree bound on the numerator determines when the corresponding homogeneous recurrence starts. With $X=\max V=M+qk$, [Transient](../lean/Transient.lean) proves the uniform bound

$$
\deg(D^{q+1}C_V)\le X+2k-2.
$$

At the minimum exponent $s$, `bounded_top` gives the following more precise table. All inequalities allow the zero polynomial by interpreting a support bound as vanishing strictly beyond the index.

| Branch for an occurring $V$ | $s$ | Upper bound on $\deg(D^s C_V)$ |
| --- | --- | --- |
| $q=0$ | $1$ | $X+k-1$ |
| $q>0$, $U$ absent | $q$ | $X+k-1$ |
| $q>0$, $\min U>0$ | $q+1$ | $X+k-1$ |
| $q>0$, $U$ occurs and $\min U=0$ | $q+1$ | $X+2k-2$ |

In the third row $B'=0$. The fourth row allows the product $D B'$ in (1) to contribute $k-1$ extra degrees.

### A single boundary decides equality

Set $r=M+k$, $L=W_r$ and $R=k+W_{r-1}$. Let $J$ count starts in $L$ of copies of $U+k$ that extend into $R$. Then

$$
[y^{r+k-1}]B'=J.
$$

Indeed at depth $r+k-1$ all earlier joins have a left endpoint greater than $r$. Only the last cut, between $L$ and $R$, can contribute. Theorem `last_only` in [Criterion](../lean/Criterion.lean) isolates it. The predicate `Crosses` tests whether some nonempty suffix $T$ of $L$ has the target as a prefix of $TR$ but fails to contain the full target as a prefix of $T$. Theorem `crossing_iff` proves its equivalence to $J>0$.

For every $q\ge1$ the coefficient at $X+2k-2$ in (1) is $-J$. The competing term has smaller degree since $k\ge2$. Thus equality in the longer bound holds exactly when this one crossing exists (`transient_iff`). When $U$ is absent, the corresponding coefficient at $X+k-1$ in the reduced formula is $+J$ (`reduced_transient_iff`).

### Attainment at arbitrary length

For $k\ge3$, choose any $a\ge m\ge1$. Let $T$ be the prefix of length $m$ of $W_{a-1}$ and put $U=[a]T$. The depth $a+1$ iterate starts with $W_a W_{a-1}$, so $U$ occurs. Its minimum is zero and its maximum is $a$. The left block $W_{a+k}$ ends in $a+k$. The right block $k+W_{a+k-1}$ starts with $k+T$. Consequently $U+k$ crosses the decisive join and $J>0$.

For every $q\ge1$, $V=U+qk$ has length $m+1$, minimum $qk$ and maximum $a+qk$. It attains degree $a+qk+2k-2$ **at the minimum denominator** $D^{q+1}$. Theorem `sharp_all_lengths` gives this construction simultaneously for all lengths at least two and all positive generations. There can be no earlier universal onset for these parameters.

The language window is also sharp. The pair $[0,0]$ never occurs, while $[k,k]$ first occurs at depth $2k-1$. The only possible new boundary producing it has left endpoint $k$ and right endpoint $k$. From there each additional shift by $k$ delays the first occurrence by exactly $k$ steps. Thus $[qk,qk]$ first occurs at depth $qk+k-1$ and has minimum exponent $q$ for $q\ge1$. A single letter $[qk]$ first occurs at depth $qk$ and has exponent $q+1$. See [Sharp](../lean/Sharp.lean), `doubles` and `singles`. The digit and pair formulas for $k\ge3$ already follow from the source preprint.

## 6. Binomial moments over all translates

Fix a normalized $U$ for which at least one translate occurs. The unnormalized binomial moments are

$$
H_m(y)=\sum_{n\ge0}y^n\sum_{j\ge0}\binom{j}{m}c_{U+jk}(n).
$$

This statistic distinguishes the absolute translation of a fixed pattern. Patterns with the same letterwise residues can have different relative letter heights and need not be translates of one another.

No convergence assumption is needed. If $j>n$, any letter of $U+jk$ exceeds the maximum letter of $W_n$. In [Moments](../lean/Moments.lean), `partialSum` adds levels through a finite cutoff. Theorems `vanish_level` and `finite_sum` justify the cutoff $n$ at coefficient $n$. Pascal's identity in `partial_identity` and stabilization of the coefficients yield exactly what expanding the two-variable identity about $z=1$ predicts. With $D'=D-y^k=D_{k+1}$,

$$
D'H_0=A+B',\qquad D'H_1=B'+y^k H_0,\qquad
D'H_{m+2}=y^k H_{m+1}.
$$

At least one term of $H_0$ is positive. Its numerator $A+B'$ is therefore a nonzero nonnegative polynomial. Section 4 applies again, beginning with index one and increasing it once per moment. Every eventual filter of $H_m$ is a multiple of $(D')^{m+1}$, and every such multiple works. The shortest order is exactly $k(m+1)$ (`moment_orders`). Even the unweighted total has a different minimum denominator from each fixed-level series.

## 7. Reproducibility, scope and prior work

[Series](../lean/Series.lean) models a series as a function from natural indices to integers. `conv` defines the Cauchy product recursively by the first coefficient of its left input. `Poly` is finite support, `Bound` is an inclusive support bound and `Degree` additionally requires a nonzero coefficient at the bound. Since $D$ has invertible constant coefficient, a polynomial identity after multiplication is a rational expression in the ring of formal series. The construction of `quotient` in [Denominator](../lean/Denominator.lean) guards the delayed coefficient at small indices. Positive $k$ and the minimum-letter inequalities justify the divisors and natural subtractions in normalization. The statements about the language and its minimum denominator require nonempty input. Absent words have zero series and every polynomial filter works.

The small checks `sample_word`, `sample_exception` and `sample_full` verify the depth-four tribonacci prefix, overlapping occurrences and two length-three examples with different minimum orders. The independent [test script](../scripts/check.py) generates iterates through depth 17 directly from the morphism for $k=2,3,4,5$. It checks all words of lengths one through four on letters zero through six for membership. From the observed factors of length at most seven it selects normalized representatives satisfying $M+2k-1\le17$. It then checks the two sources, both signs of the edge coefficient, five moment identities per class and nonsingularity of tail Hankel matrices whenever the test window is long enough. Its totals are 11,200 membership queries, 1,137 classes, 3,923 occurring words, 5,685 moment sequences and 1,415 Hankel matrices. No computation from this script enters a Lean proof. See [Audit](../lean/Audit.lean) and the [reproduction commands](../README.md).

The authors of [arXiv:2604.01488](https://arxiv.org/abs/2604.01488) derive the digit and pair formulas in Theorems 7, 14, 16 and 18. [Shivam Patel's posted solution](https://mathdb.com/p/373998/rationality-conjecture-for-factor-occurrence-generating-func) already gives the disappearing-boundary argument, the admissible exponent $q+1$ and a numerator degree bound $X+k-1+q(k-1)$. The admissible exponent is sometimes one too high. The bound here for that exponent is independent of $q$ after subtracting $X$ and improves the posted bound for $q>1$. The normalized case retains the sharper $X+k-1$ bound.

The classical root theory of multinacci polynomials offers another route to the lower bounds. See [Brauer (1950)](https://doi.org/10.1002/mana.3210040123) and the existing [trureturing formalization of multinacci irreducibility](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S0/Tower/DBonacci/Irreducibility.html). The present proof derives the ideal directly from integral sequences. No irreducibility or analytic asymptotics are assumed.

The literature search through 2026-12-27 found prior work on the bare conjecture. The further statements about the sharp transient, the two tests, recurrence ideals and translate moments have unverified priority. [Metadata](../metadata.json) records search limitations. All claims of formal verification concern the linked Lean code. The questions of priority, correspondence to the original wording and coverage of the literature remain matters for external review.
