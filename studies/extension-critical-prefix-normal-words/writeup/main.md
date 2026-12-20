# The proportion of extension-critical prefix normal words tends to zero

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** A binary word is prefix normal if no factor contains more ones than the prefix of equal length. It is extension-critical if appending a one destroys this property. We prove that the proportion of extension-critical words among prefix normal words of length $n$ is at most $20n^{-1/8}$ for all sufficiently large $n$. This proves the convergence conjecture of Burcsi, Fici, Lipták, Ruskey and Sawada. The argument counts positions whose change would destroy prefix normality and uses independent disjoint factors to control short suffixes. The complete proof is verified in Lean 4.

## 1   The question and the result

Write $P_n$ for the number of prefix normal words of length $n$ and $C_n$ for the number of extension-critical ones. These are the counts denoted by $\mathrm{pnw}(n)$ and $\mathrm{ecrit}(n)$ in [1]. Appending a zero always preserves prefix normality, so $P_{n+1}=2P_n-C_n$.

Burcsi et al. proved that $\liminf C_n/P_n=0$ in Lemma 22 of [1]. Immediately afterwards they conjectured convergence to zero. We prove a pointwise estimate.

**Theorem 1.** For all sufficiently large $n$,

$$n(C_n/P_n)^8\leq20^8,\qquad \lim_{n\to\infty}C_n/P_n=0. \qquad (1)$$

The stronger prediction $C_n/P_n=\Theta(\log n/n)$ in [1, Conjecture 23, equation (6)] remains beyond this estimate. The counting estimate in equation (7) of that conjecture was proved by Balister and Gerke [2]. It controls cumulative growth, whereas (1) concerns each individual length.

## 2   A suffix witness

Choose a uniform word $w$ of length $n$ and index its positions from zero. Write $A$ for prefix normality, $p=\Pr(A)$ and $C$ for criticality. Thus $C_n/P_n=\Pr(C)/p$, with $p>0$ since the zero word is prefix normal. Let $P(k)$ and $Q(k)$ denote the counts of ones in the prefix and suffix of length $k$, respectively.

To check prefix normality it suffices to compare the prefix with factors disjoint from it. Indeed if a length-$k$ factor starts at $s<k$, cancellation of the shared positions leaves the comparison of the first $s$ letters with those at positions $k,\ldots,k+s-1$.

**Lemma 2.** Every word in $C$ has a witness $i$ with $2i<n$ and

$$Q(i)=P(i)=P(i+1). \qquad (2)$$

**Proof.** A failing disjoint comparison after appending one must involve the new letter. Let its factor length be $i+1$. Disjointness gives $2(i+1)\leq n+1$. The failed comparison says $Q(i)+1>P(i+1)$, while the original word satisfies $Q(i)\leq P(i)\leq P(i+1)$. Integrality proves (2). $\square$

Fix $L\geq1$ with $2L\leq n$. An essential observation is that $A$ is decreasing on the last $L$ positions. Changing a one there to zero cannot decrease a prefix involved in a disjoint comparison, and cannot increase the other factor.

If $F$ is increasing and depends only on these positions, then

$$\Pr(A\cap F)\leq p\Pr(F). \qquad (3)$$

To see this, replace the bits used by $F$, one at a time, by independent copies. Conditional on all other bits, the change from a shared bit to two independent bits increases the product expectation by $(a_0-a_1)(f_1-f_0)/4\geq0$, where $a_b,f_b$ are the two indicators at bit value $b$. The last expectation is $p\Pr(F)$.

## 3   Short witnesses

Let $B_s$ consist of words in $A$ with $Q(i)=P(i+1)$ for some $0\leq i<L$. The next lemma uses only independence, (3), and a comparison with the prefix.

**Lemma 3.** Suppose that $M$ is a positive integer, $ML+L\leq n$, and $\varepsilon>0$ satisfies

$$\exp(-M\varepsilon/2)\leq p\varepsilon. \qquad (4)$$

Then $\Pr(B_s)\leq L^2p\varepsilon$.

**Proof.** Fix $0\leq t\leq i<L$. We bound the probability of the event

$$A,\qquad Q(i)\geq t,\qquad P(i+1)=t. \qquad (5)$$

If $\Pr(Q(i)\geq t)\leq\varepsilon$, (3) bounds (5) by $p\varepsilon$. The condition on the prefix can simply be dropped in this case.

Otherwise take $M$ consecutive disjoint blocks of length $i+1$ starting at position zero. Each has probability greater than $\varepsilon/2$ of containing more than $t$ ones. Indeed its first bit is one with probability $1/2$ independently of the remaining $i$ bits, whose count has the law of $Q(i)$.

On (5) every one of these blocks must contain at most $t$ ones. Independence therefore gives the upper bound

$$(1-\varepsilon/2)^M\leq\exp(-M\varepsilon/2)\leq p\varepsilon.$$

In this second case $\varepsilon<1$, so the displayed powers are nonnegative. Every short witness yields (5) with $t=Q(i)$. There are at most $L^2$ pairs to consider. The union bound finishes the proof. $\square$

The short suffix may be empty. Then $i=t=0$ and the independent blocks have length one. No exception to the argument is needed.

## 4   Long witnesses and pivotal positions

Let $B_\ell$ consist of words in $A$ with $Q(i)=P(i)$ for some $i\geq L$ with $2i\leq n$. In the last $L$ positions let $S$ be the number of ones minus the number of zeros. For $w\in A$ let $D$ count positions in that tail for which flipping the bit takes $w$ out of $A$. Write $\mathbf{1}_E$ for an indicator.

**Lemma 4.** If $0<r\leq1$, $Lr^2\geq1$ and $e^{-Lr^2}\leq p$, then $\Pr(B_\ell)\leq9rp$.

**Proof.** In each coordinate, pair the words differing just there. Since $A$ is decreasing on that coordinate, every pair contributes zero to the excess of zeros over ones inside $A$, except when only the zero member belongs to $A$. In that case its contribution is one, exactly the pivotal count. Summing gives

$$\mathbb{E}[\mathbf{1}_A D]=-\mathbb{E}[\mathbf{1}_A S]. \qquad (6)$$

Every tail zero of a word in $B_\ell$ is pivotal, because increasing the count of its witnessing suffix leaves the equal prefix untouched. Hence

$$L\Pr(B_\ell)\leq2\mathbb{E}[\mathbf{1}_A D]+\mathbb{E}[\mathbf{1}_{B_\ell}S]. \qquad (7)$$

For either sign, independence gives $\mathbb{E} e^{\pm rS}\leq e^{Lr^2}$ by $e^z\leq1+z+z^2$ for $|z|\leq1$. For any event $E\subseteq A$, put $v=2Lr^2$. The inequality $1+z\leq e^z$ implies

$$r\mathbb{E}[\mathbf{1}_E(\pm S)]\leq(v-1)\Pr(E)+e^{-v}\mathbb{E} e^{\pm rS}\leq3Lr^2p.$$

Use the negative sign for $E=A$ and the positive sign for $E=B_\ell$. Equations (6) and (7) yield the stated bound. $\square$

## 5   A self-contained density estimate

For the remaining parameter choice we need a lower bound on $p$. We adapt the decreasing bias of Balister and Gerke [2] and use a second moment. All logarithms below are natural.

**Lemma 5.** If $T\geq20000$ and $1\leq n\leq e^T$, then $p\geq e^{-2T^4}$.

**Proof.** Let $X_j=2w_j-1$, $D_0=100T$, and define a weight

$$\mu_j=\min(1,D_0/\sqrt{j+1}),\qquad W=\prod_{j=0}^{n-1}(1+\mu_j X_j).$$

This weight is nonnegative and $\mathbb{E} W=1$. Independence and the harmonic sum bound imply

$$\mathbb{E} W^2=\prod_j(1+\mu_j^2)\leq\exp(D_0^2(1+\log n))\leq e^{T^4}. \qquad (8)$$

Consider a prefix of length $k$ and a disjoint length-$k$ factor starting at $s\geq k$. A failure of the comparison has weight zero if $k\leq D_0^2$, since a positive-weight word begins with ones through those positions.

If $k>D_0^2$, put $a=D_0/\sqrt{k}$. Each prefix bias is at least $a$. In the other factor every bias is at most $a$, and the last $\lceil k/2\rceil$ biases are at most $0.9a$ because $s+\lfloor k/2\rfloor+1\geq 3k/2$. Thus the sums of biases differ by at least $D_0\sqrt{k}/20$ in favour of the prefix.

For $|z|\leq1$, the scalar estimate used in Lemma 4 gives

$$\mathbb{E}[(1+\mu_jX_j)e^{zX_j}]\leq1+\mu_j z+z^2\leq e^{\mu_jz+z^2}.$$

We apply this estimate with opposite signs on the two disjoint intervals.

## 6   Choice of scales and the limit

**End of the proof of Lemma 5.** Take $z=T/\sqrt{k}$ on the factor, $-z$ on the prefix and zero elsewhere. The exponential of the resulting signed sum is at least one on a failure. Multiplication of the scalar bounds gives a weighted probability of failure at most

$$\exp(-zD_0\sqrt{k}/20+2kz^2)=\exp(-3T^2).$$

There are at most $(n+1)^2$ comparisons. Their total weighted failure probability is at most $4e^{2T-3T^2}\leq1/2$. Thus $\mathbb{E}[\mathbf{1}_AW]\geq1/2$. Cauchy–Schwarz and (8) now give $p\geq e^{-T^4}/4\geq e^{-2T^4}$. $\square$

**Proof of Theorem 1.** Use an integer $T\geq20000$ satisfying $T^{168}\leq n\leq e^T$ and set

$$L=T^{47},\quad M=T^{120},\quad \varepsilon=T^{-115},\quad r=T^{-21}.$$

Then $2L\leq n$ and $ML+L\leq n$. Lemma 5 gives $e^{-Lr^2}=e^{-T^5}\leq p$. It also gives (4), since $M\varepsilon=T^5$ and $T^5/2\geq2T^4+115\log T$. By Lemma 2, every critical word lies in $B_s$ or $B_\ell$. Lemmas 3 and 4 give

$$C_n/P_n\leq L^2\varepsilon+9r=10/T^{21}. \qquad (9)$$

Finally take $T=\lfloor n^{1/168}\rfloor$. For large $n$ this is at least 20000, and $n<(T+1)^{168}\leq e^T$ by exponential growth. Since $(T+1)^{21}\leq2T^{21}$ for these $T$, (9) gives $n(C_n/P_n)^8\leq20^8$. The limit follows. $\square$

## 7   Verification and scope

The proof is over finite uniform probability spaces throughout. The Lean representation of a length-$n$ word is `Fin n → Bool`. The functions `pnw` and `ecrit` count words using the predicates `Normal` and `Critical`. The latter explicitly appends a one. The proof therefore does not have to infer the meaning of criticality from the recurrence for $P_n$.

| Lean theorem | Mathematical role |
|---|---|
| `separated`, `witness` | Disjoint comparisons and (2) |
| `harris`, `short_est` | Correlation and short suffixes |
| `pivot_mean`, `long_est` | Pivotal identity and long suffixes |
| `moment`, `weighted_bound` | Product estimates for biased bits |
| `density` | Lower bound in Lemma 5 |
| `quantitative` | Finite estimate (9) |
| `eighth_power` | Eventual inequality in (1) |
| `limit_zero` | Limit of the ratio of counts |

The namespace is `PN`. The final assertion `PN.limit_zero` has no hypothesis about the density, the conjectured rate or any numerical data.

A separate script enumerates all binary words through length 16 and checks the suffix and pivotal identities. For example, $P_{16}=7568$ and $C_{16}=1139$. These tests concern the definitions and early values. The asymptotic bound comes from the proof.

### References

[1] P. Burcsi, G. Fici, Zs. Lipták, F. Ruskey and J. Sawada. On prefix normal words and prefix normal forms. Theoretical Computer Science 659 (2017), 1–13. [Journal](https://doi.org/10.1016/j.tcs.2016.10.015) · [Definition 6](https://arxiv.org/pdf/1611.09017#page=12) · [Conjecture after Lemma 22](https://arxiv.org/pdf/1611.09017#page=13).

[2] P. Balister and S. Gerke. The asymptotic number of prefix normal words. Theoretical Computer Science 784 (2019), 75–80. [Journal](https://doi.org/10.1016/j.tcs.2019.03.036) · [Biased construction](https://arxiv.org/pdf/1903.07957#page=3).

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
