# Inverting return statistics at the plastic number

These technical notes accompany the Lean development in [`lean/`](../lean/Main.lean). They describe the mathematics, the experiments that suggested the proof and the boundary of the formal claims.

## 1. Why fix the entropy?

In an $S$-gap shift, successive symbols $1$ have $i$ zeros between them for some $i\in S\subseteq\mathbb N_0$. Their distance is **$i+1$**. Simon Baker and Andrei E. Ghenciu, [*Dynamical properties of S-gap shifts and other shift spaces*](https://doi.org/10.1016/j.jmaa.2015.04.092), J. Math. Anal. Appl. 430 (2015), 633–647, [preprint §4, (4.1)–(4.2) and Proposition 4.1](https://arxiv.org/pdf/1411.7167#page=13), identify the gap sets of entropy $\log_2\beta$ with binary expansions of one in base $\beta$. Their [Theorem 4.3](https://arxiv.org/pdf/1411.7167#page=14) already supplies continuum multiplicity for entropy alone in the range containing the plastic number.

Take $\beta^3=\beta+1$, $\beta>1$, and $q=\beta^{-1}$. Then $q^2+q^3=1$. For $a=(a_i)_{i\ge 0}\in\{0,1\}^{\mathbb N_0}$ put

$$
M_j(a)=\sum_{i\ge 0}(i+1)^j q^{i+1}a_i,\qquad
\mathcal N=\{a:M_0(a)=1\}.
$$

Each $a\in\mathcal N$ determines a probability distribution on positive return lengths by assigning mass $q^{i+1}a_i$ to $i+1$. This agrees with the induced weights at zero potential in Haydarov, Kadyrov, Makhmudov and Mamayusupov, [*Effective Intrinsic Ergodicity for renewal-type potentials on S-gap shifts*, p. 2, equation (1) and the formula following it](https://arxiv.org/pdf/2606.17031#page=2), taking pressure $\ln\beta$ in natural units. The simplest example here selects lengths $2,3$, hence gaps $1,2$. It has mass one by the defining cubic (`leaf_normal`).

We ask how many consecutive moments $M_1,\ldots,M_k$ determine every $a\in\mathcal N$, and how stable that determination is under small errors. This is our question. The cited correspondence supplies the setting. All formal statements below concern the masks and their series.

## 2. Results

Let $\Delta_j=M_j(a)-M_j(b)$ and $V=M_2-M_1^2$.

**Identification.** The least $k$ is two, both for all normalized masks and for normalized finite supports. Equivalently, mean and variance determine the mask. For distinct normalized masks first differing at index $n$,

$$
10^{-5}q^n < |\Delta_2|+(2n+1)|\Delta_1|.
\tag{1}
$$

Conversely, for masks agreeing at indices $0,\ldots,n-1$,

$$
|\Delta_1|\le 12.58q^n,\qquad
|\Delta_2-2n\Delta_1|\le 90.2q^n .
\tag{2}
$$

When the means coincide, the variance distance lies between $10^{-5}q^n$ and $90.2q^n$ with strict lower inequality. Thus variance gives a bi-Lipschitz embedding of each fixed-mean fibre into the line for the prefix distance $q^n$ (zero for equal masks). See [`precision`, `forward_bounds`, `fixed_mean`, `identify`](../lean/Precision.lean) and [`variance_identifies`](../lean/Main.lean).

**Large fibres.** For each integer $k\ge 0$ there is a mean attained by at least $2^k$ normalized masks, each with $5k+2$ return lengths, largest length $15k+3$. Another construction injects the entire space of infinite binary streams into a single mean fibre with unbounded supports. If the controls first differ at $n$, their variance distance lies in

$$
(10^{-5}q^{15n+1},\,90.2q^{15n+1}].
\tag{3}
$$

In particular, the variances of this family form a bi-Lipschitz copy of binary Cantor space with distance $(q^{15})^n$. These descriptions follow from [`finite_fibre`, `continuum_fibre`](../lean/Fibres.lean), [`encode_index` and `variance_metric`](../lean/Main.lean). Lean states the injections and metric inequalities directly.

## 3. Why the signed series alone cannot work

For two finite masks set $D(X)=\sum_i(a_i-b_i)X^{i+1}$. Then $\Delta_j$ is $(X\,d/dX)^jD$ evaluated at $q$. Since $q>0$, equality of the first three quantities $\Delta_0=\Delta_1=\Delta_2=0$ means a zero of order at least three. The analogous observation for convergent power series suggests looking at restricted coefficient zeros, as in Shmerkin and Solomyak, [*Zeros of {-1, 0, 1} power series and connectedness loci for self-affine sets*, §6.1, Proposition 6.1](https://arxiv.org/pdf/math/0504545#page=18). They study the locus of triple roots of signed series with constant coefficient one. Dividing $D$ by the monomial of its first nonzero coefficient and choosing the sign puts the collision problem in their class. A further requirement here is that the positive and negative digits must be realizable within two expansions of one.

Here is a finite obstruction. Read the following word from left to right, starting with the coefficient of $X$. Give the positive positions to one mask, the negative positions to the other and all remaining digits to neither.

```text
+---+++0+-+-00-0-+--0---0-++-0--------+0--
```

[`unrestricted_0`, `unrestricted_1` and `unrestricted_2`](../lean/Obstruction.lean) show that each of the three resulting signed sums vanishes by an explicit polynomial multiple of $X^3+X^2-1$. The masks differ at zero. Their common mass cannot be one by identification below (`normalization_essential`). Merely knowing that the masses coincide will therefore lose essential information.

## 4. Separating a first digit

Write $a'$ for the left shift, and $a^{(n)}$ for its $n$-fold iterate. [Moments](../lean/Moments.lean) proves existence and uniqueness of the positive cubic root and the rational bracket

$$
0.7548776\le q\le0.7548777 .
$$

Polynomial times geometric decay gives summability for every order. Reindexing yields

$$
\begin{aligned}
M_0(a)&=q(a_0+M_0(a')),\\
M_1(a)&=M_0(a)+qM_1(a'),\\
M_2(a)&=M_0(a)+q(2M_1(a')+M_2(a')).
\end{aligned}
$$

The all-ones mask maximizes each moment by termwise comparison. Substituting it into these equations gives maximum mass $H=1+2q+q^2$, and the bounds $M_1\le 12.58$, $M_2\le 90.2$. These also bound absolute differences. Only the empty and full masks attain masses zero and $H$, respectively ([Limits](../lean/Limits.lean)).

### Remainders of expansions of one

For $a\in\mathcal N$, the suffix masses $s_n=M_0(a^{(n)})$ start at $1$ and obey $s_{n+1}=s_n/q-a_n$, with $0\le s_n\le H$. Finite remainder sets in Pisot bases are classical. See Simon Baker, [*On universal and periodic β-expansions, and the Hausdorff dimension of the set of all expansions*, Theorem 1.2](https://arxiv.org/pdf/1212.1349#page=3). Here we need a specific hole in the set. The explicit transition table below is closed under every admissible step. A dash means the successor is outside $[0,H]$.

| Index | Remainder | Next on 0 | Next on 1 |
| --- | --- | ---: | ---: |
| 0 | $1$ | 1 | 2 |
| 1 | $q+q^2$ | 3 | 4 |
| 2 | $-1+q+q^2$ | 5 | — |
| 3 | $1+q$ | 6 | 1 |
| 4 | $q$ | 0 | 7 |
| 5 | $1-q^2$ | 8 | — |
| 6 | $1+q+q^2$ | 9 | 10 |
| 7 | $0$ | 7 | — |
| 8 | $q^2$ | 4 | — |
| 9 | $H$ | — | 9 |
| 10 | $2q+q^2$ | 11 | 3 |
| 11 | $2+q$ | — | 12 |
| 12 | $2q+2q^2$ | — | 13 |
| 13 | $1+2q$ | — | 6 |

Indeed the successor of $a+bq+cq^2$ on digit $d$ is $(b-d)+(a+c)q+aq^2$. The cubic and bracket suffice to check all transitions. [`reach_rest` and `no_middle`](../lean/Remainders.lean) give the crucial exclusion

$$
s_n\notin(q+q^2,1+q).
\tag{4}
$$

### Four quadratic tests

Consider two suffixes $a,b$ with equal mass and $|\Delta_1|,|\Delta_2|\le10^{-5}$. For this step the mass can be arbitrary. If the leading digits differ, orient the comparison so $d_i=a_i-b_i$ satisfies $d_0=1$. For $P(t)=(t-u)(t-v)$ put

$$
T_x=\Delta_2+(2x-u-v)\Delta_1+P(x)\Delta_0.
$$

This is the difference tested against $P(i+1+x)$. The moment recurrences imply $T_x=q(P(x+1)d_0+T_{x+1}(a',b'))$. Extract the first seven digits at $x=-1$ to get

$$
T_{-1}/q=C_{u,v}+q^6 T_6(a^{(7)},b^{(7)}),\qquad
C_{u,v}=\sum_{i=0}^6 P(i)q^id_i .
$$

For the four choices below $|{-2-u-v}|\le50$, hence $|T_{-1}|/q\le0.001$. To bound the remaining term, start at the larger root $v$ where the mass coefficient vanishes. Define

$$
B_v=90.2+(v-u)12.58,\qquad
B_x=0.755\bigl(|P(x+1)|+B_{x+1}\bigr)
\quad(6\le x<v).
$$

Then $|T_x|\le B_x$ on this integer interval by backward induction for **any** two masks. [`test_cost`, `test_split` and `cut_bound`](../lean/Dual.lean) give $|C_{u,v}|\le0.001+0.755^6B_6$. Exact rational arithmetic gives the four inequalities used in [`cuts`](../lean/Certificate.lean).

| $(u,v)$ | Bound used |
| --- | --- |
| $(6,12)$ | $C_{6,12}\le8.66$ |
| $(7,12)$ | $C_{7,12}\le6.70$ |
| $(11,23)$ | $C_{11,23}\ge-20.24$ |
| $(10,21)$ | $C_{10,21}\ge-13.74$ |

To see how the inequalities constrain signs, put $w_i=q^id_i$. For $1\le i\le6$ each nonzero $w_i$ has absolute value in $[U_i-0.0001,U_i]$, where

$$
U=(0.7549,0.5699,0.4302,0.3248,0.2452,0.1851).
$$

The first inequality reads $72+55w_1+40w_2+27w_3+16w_4+7w_5\le8.66$. Even allowing all other variables to take their lower endpoints, it rules out $w_1\ge0$ and $w_2\ge0$ separately. It also rules out $w_3>0$ using $w_3\ge0.4301$ in that case. If $w_3=0$, the third inequality rules out $w_4<0$ and the second rules out $w_4>0$. With $w_4=0$ the same two exclusions give $w_5=0$. The third now forces $w_6>0$, violating the second. Thus $w_3<0$. The last inequality then forces each of $w_4,w_5,w_6$ to be positive, even allowing the other two to be maximal. These endpoint comparisons are the linear inequalities in [`forced_signs`](../lean/Certificate.lean).

### The exceptional prefix and the hole

The remaining signed pattern is `+---+++`, precisely the prefix of the unrestricted counterexample. It uniquely specifies the two binary prefixes `1000111` and `0111000`. Each contributes $q+q^2$ to its mass since

$$
q+q^5+q^6+q^7=q^2+q^3+q^4=q+q^2.
$$

The tails can add at most $q^7H=1-q^2$. Thus the common mass lies in $[q+q^2,1+q]$. If it is a remainder of a normalized mask, (4) leaves only the endpoints. At either endpoint both tails are forced to agree, being simultaneously empty or simultaneously full. This includes the eventually constant cases.

With equal tails the second-moment difference reduces modulo the cubic to $-17-4q+51q^2$, greater than $10^{-5}$ by the bracket. This contradicts the assumed closeness. Hence the first digits agree whenever the common mass is a reachable remainder ([`locked_tails`, `forbidden_prefix` and `decode`](../lean/Separation.lean)).

## 5. From one digit to the whole mask

Return to normalized masks agreeing on the first $n$ positions. If $\delta_j$ denotes the difference on their suffixes starting at $n$, transport gives

$$
\delta_0=0,\qquad q^n\delta_1=\Delta_1,\qquad
q^n\delta_2=\Delta_2-2n\Delta_1.
$$

This follows by iterating the moment recurrences. The vanished mass difference removes the quadratic-in-$n$ term. The universal moment bounds now give (2). If $n$ is the first difference and (1) fails, both $|\delta_1|$ and $|\delta_2|$ are at most $10^{-5}$. The suffixes have equal mass and the first suffix is reachable, so `decode` gives agreement at $n$, a contradiction.

In particular, if $|\Delta_2|+(2N+1)|\Delta_1|\le10^{-5}q^N$, the masks agree through $N$ inclusive. Indeed the estimate would hold at any earlier first difference too. This gives the recovery assertion in [`recover`](../lean/Precision.lean). With exact equality of both moments we can take every $N$. With equality only of the means the shear $2n\Delta_1$ vanishes, giving the two-sided comparison on the fibre.

## 6. Building collisions of the means

The following two blocks use **one-based lengths** in a window of size 15.

$$
A=\{2,6,8,9,11\},\qquad B=\{3,4,6,13,14\}.
$$

Adjoining length 15 to either gives total mass one and first moment $m_*=9-18q+16q^2$. The two identities follow by reducing the respective polynomials modulo $X^3+X^2-1$. Consequently either unaugmented block has mass $1-r$ and first moment $m_*-15r$ for $r=q^{15}$. In place of the extra length 15, shift all return lengths of an arbitrary mask $a$ by 15. Let $J_e a$ be the resulting mask with block $e$ prepended. [Tiles](../lean/Tiles.lean) gives

$$
M_0(J_e a)=1-r+r M_0(a),\qquad
M_1(J_e a)=m_*+r M_1(a)\quad(a\in\mathcal N),
$$

where the first identity is unconditional. The cross term from translating lengths cancels the missing terminal contribution in the second.

* **Finite supports.** Prepend $k$ freely chosen blocks to the normalized leaf with lengths $\{2,3\}$. The displayed identities give a common mean for that $k$. Disjointness of the windows gives $5k+2$ selected lengths, with the last at $15k+3$. Each control bit can be read at length $15i+2$, proving injectivity. The case $k=0$ recovers the leaf. When $k=1$ the two masks both end at lengths 17 and 18, and already witness failure of the mean alone.
* **Infinite supports.** Concatenate blocks chosen by the successive digits of an infinite control. The error in mass from one is bounded and equals $r$ times the corresponding error on the tail. Iteration forces it to vanish. The difference of the mean from that of the constant control obeys the same contraction, so all means coincide. Every block contributes five lengths, ensuring unbounded supports. Controls differing first at index $n$ produce masks differing first at $15n+1$, since the first position in either block is empty and the second reads the control. Apply the fixed-mean comparison to obtain (3).

See [Coding](../lean/Coding.lean) for the exact reading positions, support counts and indexing, and [Fibres](../lean/Fibres.lean) for the bounded contraction argument and the two injections. The infinite construction realizes arbitrarily late first differences at fixed mean. Thus the exponential scale in the fixed-mean comparison is attained along a sequence tending to zero. The constants and the factor in the varying-mean estimate have no asserted optimality.

## 7. Reproduction and limits of the claim

The [exploration script](../scripts/discovery.py) uses polynomial remainders to find the two blocks among five-element subsets of the first fourteen lengths. It tests the four rational cut bounds on all $3^6$ possible continuations of a leading plus, leaving successively 42, 41, 2 and 1 candidates. It also gives a floating-point search for an unrestricted collision, checking the output exactly by integer polynomial reduction. Pruning this search may miss solutions. Neither completeness nor minimality of that search is needed.

The [Lean audit](../lean/Audit.lean) prints the definitions and requests types and axiom reports for all named theorems. In particular the infinite series have proved summability, every finite example is checked inside Lean, and the inequalities use rational endpoints. No external numeric file or script enters the proof. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The results distinguish labelled masks at the specified cubic base. Conjugacy of the corresponding shifts, optimal stability constants and the behaviour at other bases are separate questions. The entropy and measure statements in §1 are external background. Literature checks through 2026-12-26 covered S-gap entropy multiplicity, Pisot expansion theory and restricted-coefficient multiple zeros, including searches of arXiv and web indexes. Access to some indexes was limited. We found no corresponding return-moment threshold in the sources checked. Global priority remains unverified.
