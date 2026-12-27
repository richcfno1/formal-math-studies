# Exact welfare by committee overlap

## 1. Problem and conventions

A finite candidate set $C$ and a finite voter set $V$ are given. Voter $v$ approves a subset $A_v\subseteq C$. Write $s_v(T)=|T\cap A_v|$. A Thiele sequence $a$ assigns marginal values in decreasing order, allowing ties,

$$
a_0=1,\qquad 0\le a_{i+1}\le a_i.
$$

The Thiele score and utilitarian welfare of a committee $T$ are

$$
P(T)=\sum_{v\in V}p(s_v(T)),\qquad
p(s)=\sum_{0\le i<s}a_i,\qquad
H(T)=\sum_{v\in V}s_v(T).
$$

All voters have unit weight. Repeated and empty ballots are allowed. A winner maximizes $P$ over all committees of the same size. An efficient committee maximizes $H$. For $i\in W$, $j\notin W$, let $W-i+j$ denote the committee obtained by replacing $i$ with $j$. A stable committee $W$ satisfies $P(W-i+j)\le P(W)$ for every such swap. Every winner is stable.

The starting point is the utilitarian guarantee of [Lackner and Skowron, Definition 1, pp. 6–7](https://www.dbai.tuwien.ac.at/proj/sudema/papers/aij-guarantees.pdf#page=6). Taking the infimum over all winning committees in all elections accounts for the worst winner among ties. For a fixed $k>0$, we refine this by specifying a distance $d$ from an efficient committee. In the ratio set `ratios a r d`, $W$ is a winner and $U$ is efficient, with

$$
|W|=|U|=k=d+r,\quad |W\cap U|=r,\quad H(U)>0.
$$

This quantifies over pairs $(W,U)$. In particular, if several efficient committees exist, the stated distance concerns the chosen $U$. The variant `atMost a k D` permits any such pair with $d\le D$. It includes distance zero. The ratio is then one.

**Question posed in this study.** Is the following finite minimum the exact infimum for both distance $d$ and distance at most $d$, even for real marginals with flat intervals or zeros? When does a finite election achieve it? For PAV, what approval patterns can attain it at minimum electorate size, and when does local equality force global optimality?

For $d>0$ define, with $m_s=\min(r,s)$,

$$
N_s(x)=s+(k-s)x,\qquad D_s(x)=d+m_s+(r-m_s)x,
\qquad q=\min_{0\le s\le k}\frac{N_s(a_s)}{D_s(a_s)} .
$$

**Answer.** Both infima equal $q$ (`thiele_profile`). The formula also bounds every stable committee against every rival of the specified size and distance. For $q<1$, a finite election attains the infimum at distance $d$ exactly when the marginal at every minimizing index is rational. One rational minimizing marginal already suffices. Sections 5–8 give the stronger PAV conclusions.

Here $D_s(a_s)\ge d>0$, and $N_s(a_s)>0$ because $s>0$ or $a_0=1$. Index zero gives ratio one. Thus $0<q\le1$. The case $k=1$ gives $q=1$. No normalized ratio is assigned to elections with zero optimal welfare, although the comparison without division applies to them.

## 2. The exchange identity

Use disjoint parts $L=W\setminus U$, $I=W\cap U$, and $J=U\setminus W$. Their sizes are $d,r,d$. For one ballot $B$, write

$$
x=|B\cap L|,\quad y=|B\cap I|,\quad z=|B\cap J|,\quad s=x+y.
$$

For a set $E\subseteq W$ let $x_E=|E\cap B|$. The sum of that ballot's score gains over removals from $E$ and additions from $J$ is

$$
G_E=z(|E|-x_E)a_s-(d-z)x_Ea_{s-1}.
$$

Indeed, the gain is $a_s$ on a swap from a disapproved to an approved name and $-a_{s-1}$ on the reverse. In every other case it vanishes. When $s=0$, $x_E=0$, so the value at the previous index is immaterial. Lean uses the natural index $s-1=0$ in this case.

The key choice is to give swaps removing common names weight $1-q$. Define

$$
\begin{aligned}
R(B)&=d\{s-q(z+y)\}+G_L+(1-q)G_I\\
&=(d-z)(s-qy)(1-a_{s-1})\\
&\quad +z\{N_s(a_s)-qD_s(a_s)\}\\
&\quad +zq(1-a_s)(m_s-y).
\end{aligned}
$$

The second equality follows by expansion. The three displayed terms are nonnegative. The first uses $y\le s$ and $q\le1$, the second the definition of $q$, and the third $y\le m_s$. This decomposition retains how closely each ballot fits the prescribed overlap.

Put $\ell_{ij}=P(W)-P(W-i+j)$. Summation gives the exact identity (`accounting`)

$$
d\{H(W)-qH(U)\}
=\sum_v R(A_v)
 +\sum_{j\in J}\sum_{i\in L}\ell_{ij}
 +(1-q)\sum_{j\in J}\sum_{i\in I}\ell_{ij}.
$$

For stable $W$ this proves $H(W)\ge qH(U)$. Stability against challengers in $J$ suffices. At fixed $k$, $N_s$ is independent of $d$ and

$$
D_s(a_s)=k\,a_s+(1-a_s)\min(k,d+s)
$$

is nondecreasing in $d$. Thus the guarantee is nonincreasing in distance (`distance_mono`). This gives the bound at distance at most $d$, including distance zero.

**Exact equality.** Assume $q<1$ and $W$ stable. Equality holds if and only if every swap from $W$ into $J$ ties in score and every ballot passes all three tests below (`equality_iff`).

1. $z=d$, or $s=0$, or $a_{s-1}=1$.
2. $z=0$, or $s$ minimizes $N_s(a_s)/D_s(a_s)$.
3. $z=0$, or $a_s=1$, or $y=m_s$.

The first test uses $s-qy>0$ whenever $s>0$. The second and third follow from strict positivity of $D_s(a_s)$ and $q$. Each test exactly captures the vanishing of its term. The tests retain partial approvals of $J$ where permitted. Their hypotheses include stability, so they impose no spurious restrictions on names outside the union.

## 3. From local errors to an exact guarantee

Suppose each swap into $J$ gains at most $\varepsilon$. Summing the lower bounds $-\varepsilon$ for the losses gives

$$
q H(U)\le H(W)+\{d+(1-q)r\}\varepsilon .
$$

For $q=t/b$ with integers $b>0$ and $t\ge0$, strict failure of the exact guarantee implies $tH(U)-bH(W)\ge1$. Hence

$$
b\{d+(1-q)r\}\varepsilon<1
\quad\Longrightarrow\quad
qH(U)\le H(W).
$$

For PAV a denominator at a minimizing index is $b=k+s(d+m_s)\le k(k+1)$. Thus any nonnegative tolerance with $k^2(k+1)\varepsilon<1$ suffices, uniformly in the number of voters (`pav_rounding`). This is an absolute tolerance in total score. The conclusion bounds welfare at a stopping point. It does not assert that the stopping point maximizes score or that the threshold itself is optimal.

## 4. Exactness for real marginal sequences

### Construction with integer voters

Choose $k+d$ candidates and a $k$-set $W$. Let $J$ be its complement. Choose $I,S\subseteq W$ of sizes $r,s$ nested in one another. Then $|I\cap S|=m_s$. Put $U=J\cup I$ and $B=J\cup S$. There are $b>0$ identical ballots $B$, and each name outside $B$ has $t\ge0$ private supporters who approve just that name. Write $x=t/b$.

For a committee containing $n$ names in $B$, the score is $bp(n)+t(k-n)$. If

$$
a_s\le x\le a_{s-1},
$$

the successive differences of $p(n)-xn$ are nonnegative up to $s$ and nonpositive afterwards. In particular $W$ wins. At $s=0$ the construction uses $x=1$. Also $t\le b$, and $U$ contains exactly $\min(k,d+s)$ names of $B$, the largest feasible number. Therefore $U$ is efficient. The welfare totals are $bN_s(x)$ and $bD_s(x)$ (`realize`).

For rational $a_s$ take $x=a_s$. This realizes the piece for any such $s$, including a minimizing one. For $q=1$, index zero always works.

### Approximating an irrational minimum

To show that $q$ is the greatest lower bound, let $q<Q\le1$ and choose the **first** $s$ with $N_s(a_s)-QD_s(a_s)<0$. Then $s>0$ and $a_s<a_{s-1}$. In fact, if these two marginals were equal to $x$, the difference from the preceding index in the tested expression would be

$$
(1-x)\{1-Q(m_s-m_{s-1})\}\ge0.
$$

This contradicts first failure. The strict drop matters for fitting integer electorates between adjacent marginal values.

Let $\Delta=QD_s(a_s)-N_s(a_s)>0$. Choose a rational $x$ strictly between $a_s$ and $\min(a_{s-1},a_s+\Delta/k)$. Such $t/b$ can be obtained by taking sufficiently large $b$ and $t=\lfloor ba_s\rfloor+1$. The increase of $N_s(x)-QD_s(x)$ is at most $k(x-a_s)<\Delta$. The finite construction thus has ratio below $Q$. When $Q>1$, index zero suffices. This proves `exact_profile` and, together with monotonicity, `distance_exact`.

### Obstruction to attainment

Every ratio of welfare totals is rational. Suppose $q=t/b<1$ with $b>0$ and $s$ is any minimizing index. Then $s<k$, since the last piece is one, and

$$
\{b(k-s)-t(r-m_s)\}a_s=t(d+m_s)-bs.
$$

The coefficient on the left is strictly positive, since $r-m_s\le k-s$ and $t<b$. The right side is consequently nonnegative. This proves rationality of $a_s$ by an explicit ratio of natural numbers. Conversely one rational minimizing marginal gives a finite realization. See `contact_rational` and `attainment_iff`. At two seats and zero overlap with $a_1<1$, the exact value is $(1+a_1)/2$, attained exactly for rational $a_1$ (`two_seats`).

## 5. Locating every PAV minimum

For PAV, $a_s=1/(s+1)$. Clearing the marginal denominator gives

$$
f_s=\frac{T_s}{B_s},\qquad
T_s=k+s^2,\qquad B_s=k+s(d+\min(r,s)).
$$

Take $b=s+1,t=1$ in Section 4. This realizes $H(W)=T_s$ and $H(U)=B_s$ with exactly $s+1+(k-s)=k+1$ voters. The candidate set has size $k+d$, forced already by the union of the two committees.

A single increasing integer function locates all minimizers. Put

$$
c_r(s)=
\begin{cases}
s(s+1)&s<r,\\
s^2+3s+1&s\ge r.
\end{cases}
$$

The adjacent cross product $T_{s+1}B_s-T_sB_{s+1}$ is $d(c_r(s)-k)$ for $s<r$ and $k(c_r(s)-k)$ otherwise. Both factors multiplying the difference are positive. Consequently $0\le s\le k$ minimizes exactly when

$$
(s=0\ \text{or}\ c_r(s-1)\le k)
\quad\text{and}\quad k\le c_r(s).
$$

Two distinct minimizers must be consecutive, with $c_r(s)=k$ at the smaller one. See `step_test`, `minimizer_iff` and `adjacent`. For example, eight seats give the following bounds.

| Distance at most | Overlap at least | Minimizing index at that distance | Worst welfare ratio |
| ---: | ---: | ---: | ---: |
| 1 | 7 | 3 | $17/20$ |
| 2 | 6 | 3 | $17/23$ |
| 5 | 3 | 3 | $17/32$ |
| 6 | 2 | 2 | $1/2$ |
| 8 | 0 | 2 | $1/2$ |

In the unrestricted case $d=k$, the exact value is $(k+s^2)/(k(s+1))$ for any $s$ satisfying $s(s+1)\le k+1\le(s+1)(s+2)$. For $u=\sqrt{k}$ this gives

$$
kq=2u-2+\frac{(s+1-u)^2+1}{s+1}.
$$

The last term is positive and at most one. Indeed $s\le u\le s+2$, so $(s+1-u)^2\le1\le s$ for $s>0$. The exception $s=0$ forces $k=1$. Hence

$$
\frac{2}{\sqrt{k}}-\frac{2}{k}
<q\le
\frac{2}{\sqrt{k}}-\frac{1}{k}.
$$

Theorem `pav_remainder` takes $u\ge0$ with $u^2=k$ explicitly.

## 6. Incidence structure of the smallest PAV examples

For this section and the next two, suppose $k\ge2$, $d>0$, $H(U)>0$, $W$ stable for PAV and $H(W)=qH(U)$. The structure `Extremal` records precisely these conditions with the size and intersection constraints. It requires neither optimality of $U$ nor global optimality of $W$. Evaluating the first positive index gives $q<1$ (`harmonic_nontrivial`).

Fix a challenger $j\in J$. Let $F_i$ denote all voters approving $i$ and let $s_v=s_v(W)$. The first equality test implies that anyone outside $F_j$ has $s_v\le1$. For $v\in F_j$, the other tests imply that $s_v$ is a minimizing index with $0<s_v<k$ and $|A_v\cap I|=\min(r,s_v)$. The endpoints are excluded because their pieces are one.

Give voter $v$ weight $w_v=1/(s_v+1)$ on $F_j$ and $w_v=1$ elsewhere. Define $M_j=\sum_{v\in F_j}w_v$. Since each swap $i\to j$ ties,

$$
\sum_{v\in F_i}w_v = M_j \qquad (i\in W).
$$

This follows directly from the gain formula. A voter losing an approval and missing $j$ loses one full point because the original approved count was exactly one. A voter gaining an approval contributes the stated harmonic marginal. The two indicators cancel when both names are approved.

Summing over the $k$ incumbent columns and the column of $j$ gives

$$
(k+1)M_j
=\sum_v w_v(s_v+\mathbf1_{v\in F_j})
=|\{v:s_v>0\}|=:N.
$$

Each represented voter contributes exactly one. The unrepresented contribute zero since none approves $j$. In particular $M_j$ is independent of the choice of $j$.

**Population bound.** The common mass is positive by $H(W)=qH(U)>0$. Choose $v\in F_j$. It misses an incumbent $i$ since $s_v<k$. If $F_i$ were contained in $F_j$, its mass would be strictly smaller. Thus $F_i$ contains a voter outside $F_j$, of weight one. This proves $M_j\ge1$ and $|V|\ge N\ge k+1$.

**Rigidity at $|V|=k+1$.** All voters are represented and $M_j=1$. If $F_i\subseteq F_j$, then $F_i=F_j$ by positivity and equal masses. Otherwise a single voter outside $F_j$ accounts for the whole mass of $F_i$. It follows that every voter of $F_j$ approves exactly the same set $S$ of incumbents. The mass equation gives $|F_j|=|S|+1\ge2$. Any $i\in S$ has more than one supporter. Applying the same dichotomy to every other challenger shows that all challengers have this same supporter set $F$.

Consequently the entire incidence pattern on $W\cup U$ is determined by the following conditions.

* There is $S\subseteq W$ whose size $s$ minimizes $f_s$, with $|S\cap I|=\min(r,s)$.
* Exactly $s+1$ voters form a bloc approving $S\cup J$ on the union.
* The remaining voters are in bijection with $W\setminus S$. Each approves its own incumbent alone on the union.

Conversely these conditions give welfare totals $k+s^2$ and $k+s(d+\min(r,s))$ by counting the column sizes. They therefore force equality. The formal statements are `minimal_iff` and `canonical_tight`. Outside approvals are unconstrained by the pattern, subject to the hypothesized stability. The construction `minimal_witness` realizes each minimizing size with a global winner and an efficient rival.

## 7. A gap above the least represented population

Since blank ballots can be appended freely, a gap for the total electorate would be false. Count only the $N$ voters represented by $W$. Let $t$ satisfy $k<c_r(t)$, so every minimizing index is at most $t$. One can take the largest minimizing index for the strongest estimate.

If $M_j>1$, the incumbent found in the population bound must have a second supporter. Every voter weighs at least $1/(t+1)$ since each $j$-supporter has a minimizing count, and all other voters have unit weight. This proves (`Extremal.gap`)

$$
N=k+1 \quad\text{or}\quad
N(t+1)\ge(k+1)(t+2).
$$

**Sharpness for infinitely many sizes.** Take $s\ge1$, $k=s(s+2)$, $r=0$, and $t=s$. Then $s$ is minimizing and $k<c_0(s)$. Use two disjoint $k$-sets $W,U$. Partition $W$ into $s+2$ blocks of size $s$. One voter per block approves that block and every candidate in $U$. Each incumbent also has one private voter. Thus

$$
N=(s+2)(s+1),\qquad k+1=(s+1)^2,\qquad N(s+1)=(k+1)(s+2).
$$

Every name in $U$ has $s+2$ approvals and every incumbent has two, so $U$ is efficient and the ratio is $2/(s+2)=f_s$. To see that $W$ wins, weight each block voter by $1/(s+1)$ and each private voter by one. Every column has weight $1+1/(s+1)$. These weights are supporting slopes of the voters' scores at $W$. Therefore the score increase to any other $k$-set is bounded by the change in weighted approvals, which is zero. The Lean construction `Partition.attained` verifies both global objectives and equality at the second bound.

## 8. Why six seats force global optimality on the union

If $k>c_r(1)$, a supporter of any challenger has at least two incumbent approvals. The first equality test forces that voter to approve every challenger. Hence all columns of $J$ have the same supporter set $F$. This condition is automatic for $k\ge6$ since $c_r(1)\le5$. It can already hold for smaller $k$.

Give all voters the weights of Section 6, now independent of the challenger. For every voter and every $n$,

$$
p(n)-p(s_v)\le w_v(n-s_v).
$$

Indeed a voter in $F$ has the next harmonic marginal as slope. Everyone else has count zero or one and slope one is valid. All columns of $W\cup U$ have the same weight, so summation proves that $W$ globally maximizes PAV score over $k$-subsets of the union (`Extremal.global_score`).

To verify optimal welfare of $U$, write the ordinary support of a name $i$ in the union as

$$
|F_i|=M_j+\sum_{v\in F_i\cap F}(1-w_v).
$$

For $i\in L$ and $l\in U$, $F_i\cap F\subseteq F_l\cap F$. This is immediate for $l\in J$. Otherwise a voter in $F$ approving $i$ approves an incumbent outside $I$, so the maximal intersection rule $y=\min(r,s_v)$ forces the voter to approve all of $I$. Thus $|F_i|\le |F_l|$. Replacing any part of $U$ by equally many names from $L$ cannot increase welfare (`Extremal.global_welfare`). In particular, when there are no other candidates, both committees are global optima (`Extremal.global`).

**Five seats suffice for failure.** Use incumbents $0,1,2,3,4$ and challengers $5,6,7,8,9$. For each $i=0,1$ introduce three ballots

$$
\{i,5,7,8,9\},\qquad\{i,6\},\qquad\{i,5,6,7,8,9\}.
$$

For each of $2,3,4$ introduce two singleton ballots. Every voter has one incumbent approval. Every challenger has four supporters. All 25 swaps tie. The welfare totals are $12$ and $20$, giving the exact value $3/5$. Yet replacing $0,1$ together with $5,6$ raises PAV score from $12$ to $13$. Theorem `Five.counterexample` verifies the full example. `Five.scaled` proves twice the score agrees with a natural-number computation when all counts are at most two. `Five.checks` checks these finite conditions by Lean kernel reduction.

## 9. Relation to the literature and scope of verification

[Lackner and Skowron, Artificial Intelligence 288 (2020), Theorem 2](https://doi.org/10.1016/j.artint.2020.103366) gave PAV bounds $1/(2+\sqrt{k})$ and $2/\sqrt{k}$. Their [proof on pp. 7–8](https://www.dbai.tuwien.ac.at/proj/sudema/papers/aij-guarantees.pdf#page=7) already compares a challenger with incumbent names. [Skowron, Theorem 4 and Proposition 4, pp. 28–30](https://comsoc-community.org/assets/proceedings/comsoc-2023/PiotrSkowron.pdf#page=28) studies convex Thiele marginals and uses a cohesive group together with singleton support. [Baychkov, arXiv:2611.33521v1, Appendix A.3, Corollary 22](https://arxiv.org/pdf/2611.33521#page=21) proves the lower bound $2/\sqrt{k}-2/k$ for PAV committees stable under single swaps and gives a bounded local search result. Section 5 makes the finite difference from that lower bound explicit.

The approach here combines all challenger swaps with a distinct coefficient for removals from the intersection. The resulting ballot terms allow the real-marginal problem and equality conditions to be handled together. The later population, gap and global conclusions use the harmonic marginal specifically. The [search record](../metadata.json) describes the coverage and limitations of the prior-art check. No claim of independently established priority or peer review is made.

The mathematical results use only the Lean modules imported by [Main](../lean/Main.lean). All divisions used as welfare ratios have positive denominators by hypothesis or by the construction. The proof of `contact_rational` establishes the subtraction bounds before casting differences of natural numbers. At $d=0$ the formulas for the finite minimum are unused. The approximate result concerns the sum of all voter scores, and the five-seat computation checks a fixed instance. Neither uses the [independent Python examples](../scripts/check_profiles.py) as certificates.
