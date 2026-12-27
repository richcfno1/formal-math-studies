# Dependent hazards and the geometry of optimal inspection laws

## 1. The question

Given an integer $n\ge4$ and $1<(n-1)p<2$, what is the largest guaranteed rescue probability? Which distributions of inspection orders attain it, which joint hiding laws enforce it, and what can be inferred from small deviations from optimality?

[Lidbetter, Section 2](https://arxiv.org/pdf/1902.05432#page=4) studies rescue in an ordering game with survival probabilities. [Hellerstein and Lidbetter](https://arxiv.org/abs/2104.10236) discuss search and sequential testing through polymatroid games. Here a target is always safe and the hider controls the dependence of failure indicators subject to their individual means. The two randomizations are independent. All nonterminal observations are identical, so private randomness can be sampled in advance to produce a permutation.

A rank assignment $r$ is a permutation of a finite linearly ordered type. Lower ranks come first. For each fixed target $i$, the hazard law $q$ is on subsets $T$. Each $j\ne i$ has inclusion probability $p$. A possible mark at $i$ is ignored, so erasing it and merging identical outcomes preserves the entire game. In [Base](../lean/Base.lean), a probability law is a positive normalized real linear functional on functions on a finite set. Point indicators give its probability vector. Every function is the sum of its values times these indicators.

Write $m=n-1$, $u=mp-1$ and $v=1/2-u/6$. For a search law $s$ put

$$
B_{ij}=\Pr_s(r(j)<r(i)),\qquad R_i=\sum_j B_{ij},\qquad
L_{ijk}=\Pr_s(\max(r(j),r(k))<r(i))
$$

for distinct triples and extend $L$ by zero on repetitions. Let $H_i=\sum_{j,k}L_{ijk}$ with ordered pairs. Each unordered pair contributes one to $\sum_i R_i$. Each unordered triple contributes two to $\sum_i H_i$.

## 2. A floor valid under arbitrary dependence

Fix $i,T$. Let $K=|T\setminus\{i\}|$ and let $M$ be the number of marked sites preceding the target. Put $C=(M-1)_+$. The win indicator is $1-M+C$, so for every legal $q$ the success probability equals

$$
1-pR_i+\mathbb E_q\mathbb E_s C.
$$

Pointwise $KC\ge M(M-1)$. The expectation of the right side is the sum of the triple probabilities over distinct ordered marks. Thus $L_{ijk}\ge c\ge0$ on distinct triples implies $\mathbb E_s C\ge c(K-1)$, including $K=0$. A rank bound $R_i\le m/2+a$ then gives the global guarantee

$$
v-pa-u(1/3-c).
$$

This proves [robust_floor](../lean/Floor.lean). Setting $a=0$ and $c=1/3$ works for a uniform permutation, by invariance under label swaps. It also works for every law with those ranks and triple probabilities.

## 3. How the hider tests the search law

For target $i$ put mass $A=(1-u)/m$ on each singleton other than $i$ and $B=u/[m(m-1)]$ on each ordered pair of distinct other sites. Both orientations count toward the same two-element set. The law has unit mass and each required marginal is $A+2(m-1)B=p$. Its payoff is

$$
W_i=1-pR_i+B H_i.
$$

The permutation totals give $\sum_i W_i=nv$. This proves the matching upper bound and supplies an optimal hider. Take a uniform target and the preceding conditional laws.

If the searcher guarantees $v-\varepsilon$, then $v-\varepsilon\le W_i\le v+m\varepsilon$ at every label. For any two pairs $jk,ab$ disjoint from the target, add

$$
z(\delta_{\{j,k\}}-\delta_{\{a,b\}}+\delta_{\{a\}}+\delta_{\{b\}}
-\delta_{\{j\}}-\delta_{\{k\}}),\qquad z=\min(A/2,B).
$$

The pairs may overlap. This perturbation preserves both normalization and all inclusion probabilities. The singleton and pair budgets cover the entire negative part. Its payoff increment is $z(L_{ijk}-L_{iab})$. Reversing the pairs therefore bounds the oscillation within a row by $D=n\varepsilon/z$.

Compare labels $i,j$ in a triple $ijk$ and take a fourth label $\ell$. The triples $ik\ell$ and $jk\ell$ each have total last probability one. Their terms at $k$ and at $\ell$ differ by at most $D$ each. This compares $L_{ik\ell}$ and $L_{jk\ell}$ within $2D$. Two more within-row comparisons bound any two last probabilities in $ijk$ within $4D$. Their sum is one. Consequently [Stability](../lean/Stability.lean) gives

$$
|L_{ijk}-1/3|\le 8D/3,\qquad p|R_i-m/2|\le m\varepsilon+8uD/3.
$$

For $\varepsilon=0$ this proves necessity. The hypotheses $n\ge4$ and $0<u<1$ enter in the fourth-label argument and positivity of the transfer. No optimal-face claim is made at either endpoint. The stability constants for the searcher are upper bounds.

## 4. Which pair biases can survive?

Put $D_{ij}=B_{ij}-1/2$ off the diagonal and zero on it. The optimality test forces skew symmetry and zero row sums. These are the only local restrictions at the uniform law.

Choose for each $a\ne b$ a permutation starting with $a,b$. Transfer one signed unit from that atom to the permutation with its first two labels exchanged. This raises $B_{ab}$ by one, lowers $B_{ba}$ by one, and leaves every triple-last observation unchanged. Indeed, neither leading label can be last in any triple involving both. Sum these transfers with coefficients $tD_{ab}/2$ over ordered pairs. The resulting bias is $tD$, with central expected ranks. The modified law stays nonnegative whenever

$$
|t|\sum_{a,b}|D_{ab}|\le 2/n!.
$$

The theorem [directions](../lean/Main.lean) proves necessity and realizability up to positive scale. Setting $D_{01}=D_{12}=D_{20}=1$, adding the reverse entries with opposite signs and taking all others zero gives a biased optimum. Thus even after reversing the order, uniform minima in triples and central ranks impose less than fairness in all sets of size at most three. Compare [Alon, Itoh and Nagatani, Section 1](https://web.math.princeton.edu/~nalon/PDFS/minwise6.pdf#page=2). The sufficient radius above need not be maximal.

## 5. Recovering all equalizing hiders

Encode the joint law by $z(i,A)$ where $A=T\cup\{i\}$. Only $i\in A$ is relevant. The payoff of a pure order is the sum over nonempty $A$ of the entry belonging to the earliest member. This description makes sense for signed tables as well.

**Inversion.** This sum is constant on all orders if and only if the entries are constant within each $A$. For $a,b\in S$, order first all sites outside $S$, then $a,b$, then the remainder. Swap the displayed pair. The payoff difference is exactly

$$
\sum_{\{a,b\}\subseteq A\subseteq S} (z(a,A)-z(b,A)).
$$

All these differences vanish for a constant payoff. Induction over proper subsets forces the individual differences to vanish. Conversely constant entries within each set plainly suffice. See [Blocks](../lean/Blocks.lean) for the finite sorting construction and [Flat](../lean/Flat.lean) for the inversion.

**A relaxed constraint.** Write $w_A=\sum_{i\in A}z(i,A)$. For now require only nonnegativity, total mass one and $\sum_A |A|w_A=1+mp$. Averaging over uniform orders gives a success probability of $\sum_{A\ne\varnothing}w_A/|A|$. Its excess over $v$ is exactly

$$
\sum_{A\ne\varnothing} w_A\frac{(|A|-2)(|A|-3)}{6|A|}.
$$

Each summand is nonnegative. Outside sizes two and three the coefficient is at least $1/12$. Hence an upper bound $v+\varepsilon$ against every order leaves at most $12\varepsilon$ mass outside those sizes. At equality, every order must have the same payoff since the uniform law gives each order positive mass. Inversion now forces a uniform conditional target in each positive-mass set. These two conditions also suffice.

**Return to the original model.** The conditional margins in [Admissible](../lean/Dual.lean) are written without divisions, so zero target masses are allowed. Summing over other labels gives the relaxed mean constraint. When the table equalizes, the mass that $i$ is the target and $j$ a hazard equals the mass of the reversed event. Those masses equal $p$ times the respective probabilities of the two targets. Since $p>0$, all targets are equally likely. This finishes [hider_iff](../lean/Main.lean). The conditional marginals remain part of admissibility throughout this last statement.

## 6. Independent checks and limits

[The script](../scripts/check.py) solves square incidence systems over the rationals and compares the original win events directly. It computes the rank of the order-by-race matrix after subtracting a reference order, checking the predicted equalizer codimension $\sum_{A\ne\varnothing}(|A|-1)$. The inequality and classification proofs cover arbitrary finite sizes in the stated range independently of these checks. Different site marginals, higher hazard bands and the maximal feasible pair-bias polytope remain outside the results.
