# Coherent station losses in real polynomial phase retrieval

## 1. Measurements and exact recovery

Let $V_d$ consist of real polynomials of degree below $d\ge1$, including zero. A station $i$ is a finite multiset $J_i$ of real sites. A site $a$ of multiplicity $m$ asks for the $m$ coefficients

$$
[X^k]p(X+a),\qquad 0\le k<m.
$$

These are the derivatives divided by the corresponding factorials. All coefficients in a station are known up to a common sign. The sign is allowed to depend on the station and the signal. This model covers independent absolute values when every station has size one. It also covers stations that retain relative signs between sites. The cost is $w_i=|J_i|$ and $W(S)=\sum_{i\in S}w_i$. Repeated readings are charged separately.

For a set $A$ of stations write $M(A)$ for the multiset union, taking **maximum** multiplicity at each site. Write $h(A)=|M(A)|$. Every polynomial vanishing on those readings is divisible by

$$
K_A(X)=\prod_{a\in M(A)}(X-a)
$$

with multiplicities. Indeed divisibility by $(X-a)^m$ is equivalent, after translation, to vanishing of the first $m$ coefficients. The formal proof uses the multiset of real roots. A nonzero polynomial has at most its degree in real roots counted with multiplicities. Conversely $K_A$ is monic with exactly that multiset of real roots. Thus the ordinary linear data on $A$ are injective on $V_d$ exactly when $h(A)\ge d$.

The real complement property of Balan, Casazza and Edidin [1], as stated in [2, Definition 2 and Theorem 3], motivates the following station criterion. For a surviving set $S$, exact recovery up to global sign holds precisely when

$$
\forall A\subseteq S,\qquad h(A)\ge d\quad\text{or}\quad h(S\setminus A)\ge d. \tag{1}
$$

Two signals giving identical signed-orbit data have their difference silent on one side and their sum silent on the other. Condition (1) forces equality up to global sign. If both sides fail, put $u=K_A$, $v=K_{S\setminus A}$. The signals $u+v$ and $v-u$ have the same station data and do not differ by a global sign. This remains true if one signal is zero. See `complement` and `defeat`. We credit the complement method and the sum/difference construction to prior work.

## 2. Known erasures and arbitrary replacements

A report may omit a known set $U$ of at most $r$ stations and disagree arbitrarily with the underlying measurements on at most $e$ others. The corrupted locations are unknown. A reported vector at a bad station can be arbitrary. The Lean relation `recover` compares two possible explanations of a common report, allowing a different bad set in each explanation.

Put $b=r+2e$. Exact recovery holds if and only if (1) holds after **every deletion of at most $b$ stations**. In one direction take the union of the erased and two bad sets. Conversely any deletion of size at most $b$ splits into disjoint sets of sizes at most $r,e,e$. Given ambiguous signals on the rest, erase the first set and report the opposite candidate's data on each of the other two. Both signals explain the report. This is `correction`.

## 3. Scalar cost and rigidity

We count only active stations, whose weights are positive integers. The separation criterion implies the following purely numerical obstruction. If $A\subseteq S$ and $W(A)<d$, then $W(S\setminus A)\ge d$. With no losses one needs cost at least $d$. Equality requires just one active station, since otherwise a singleton and its complement would both cost less than $d$. A single station of size $d$ works by the multiplicity argument.

For a separating survivor set with $w_i\le t$, accumulate stations to the point just before the total first reaches $d$. This produces $A$ with

$$
W(A)<d\le W(A)+t,\qquad W(S\setminus A)\ge d.
$$

Hence $W(S)+t\ge2d$. Equality has a strong consequence. Every subset of cost below $d$ has cost at most $d-t$, since its complement has cost at least $d$. The crossing subset must cost $d-t$ and the complement costs $d$. Adding any single element of the complement cannot fall into the forbidden interval $(d-t,d)$, so each such element costs $t$. In particular $t$ divides $d$. Removing one of these elements from the complement produces another subset of cost $d-t$. Applying the same reasoning again forces every element of the original crossing subset to cost $t$. The argument is formalized in `saturation`.

Now allow one loss. Delete a most expensive station of cost $t$. The survivors cost at least $2d-t$, so the original design costs at least $2d$. Equality implies uniform cost $t$ everywhere, with $d=kt$ and $2k$ stations. For each additional loss, remove any one station and apply the preceding lower bound, adding at least one to the price. Equality when $b\ge2$ requires each possible first deletion to cost one. This yields the lower bound $2d+b-1$ and the size rigidity of `uniform_size`.

### The role of overlap

With $d=kt$, $2k+b-1$ stations of size $t$ and $b$ losses, every $k$-subset must satisfy $h(A)=kt$. Keep that subset and any $k-1$ other stations. The others cost at most $(k-1)t<d$. For $k\ge2$ every pair belongs to some such $k$-subset. If two stations shared a site, maximum multiplicity would give strictly fewer than $kt$ independent readings there. All station supports must therefore be pairwise disjoint. For $k=1$, a single station already spans and no such restriction is needed.

Conversely after the allowed losses at least $2k-1$ stations survive. One side of every partition contains at least $k$ stations and has reach at least $d$ under these support conditions. Taking $t$ repeated copies of a distinct real site at each station gives explicit designs. Combining this observation with the price rigidity proves `resource_law` and `optimal_design`, including the exceptional case $d=1$. Intermediately, `perfect` uses the parameter $b-1$ when $b>0$.

## 4. Site count and installation charges

Use $b=m+1$ with $m\ge0$. Remove $b$ largest stations and let $u$ be the largest surviving weight. At least one station survives. Put $l=\lceil d/u\rceil$. Indexing order does not matter in a tie. The remaining array costs at least $2d-u$. If it had at most $2l-2$ stations, it could be split into two sets of at most $l-1$ stations each, violating (1). Returning the removed stations gives the simultaneous inequalities in `tradeoff` for original cost $W$ and station count $N$,

$$
d\le lu,\qquad W\ge2d+mu,\qquad N\ge2l+m. \tag{2}
$$

Thus under the cap $N\le2k+m$ the scalar price is at least $2d+m\lceil d/k\rceil$. If $d=kt$, the uniform construction with $2k+m$ stations of size $t$ attains $2d+mt$. For $m\ge1$, remove any one station and apply the capped lower bound for $m-1$. At equality that removed station costs at most $t$. Since this holds for every station and $2d+mt=(2k+m)t$, equality requires every slot to be used at size $t$. The same support rule follows. These are `limited`, `fixed_limit` and `limited_equality`. For instance $d=6$, one unknown replacement and at most five stations give $b=2$, $m=1$, $k=2$, $t=3$ and price fifteen.

Suppose instead that a station costs an additional integer $c\ge0$ to install. For any divisor representation $d=kt$ satisfying

$$
2c(k-1)\le mt\le2c(k+1), \tag{3}
$$

the exact minimum of $W+cN$ is $2d+mt+c(2k+m)$. To compare this design to a possible $(l,u)$ from (2), it suffices to show $mt+2ck\le mu+2cl$. Multiply by $l$ and use $kt\le lu$. The remaining inequality is $(l-k)(mt-2cl)\le0$, which follows from (3) for integer $l$. See `discrete_minimum` and `tariff_optimum`. Condition (3) is sufficient. We make no claim that a divisor satisfying it always exists.

## 5. Exact diameter with heterogeneous error limits

Let $\epsilon_i\ge0$. At each undamaged station all entries can differ by at most $\epsilon_i$ from the reported vector after a common sign is chosen. In addition we allow the same erasures and arbitrary replacements as before.

For $A\subseteq S$ let $B_A$ be the set of polynomials $u\in V_d$ with all their measured Taylor coefficients at $i\in A$ bounded in magnitude by $\epsilon_i$. Write $C_A(R)$ for the statement that every $u\in B_A$ has all its ordinary coefficients bounded by $R$. For any fixed $R\ge0$ the following are equivalent.

* For every report, any two feasible polynomials $p,q$ have $\min(\|p-q\|_\infty,\|p+q\|_\infty)\le2R$, using the coefficient norm.
* For every $D\subseteq S$ with $|D|\le r+2e$ and every partition $A,B$ of $S\setminus D$, at least one of $C_A(R)$ and $C_B(R)$ holds.

On the common good stations choose the side according to whether the signs used by the two explanations agree. The triangle inequality puts $(p-q)/2$ in $B_A$ and $(p+q)/2$ in $B_B$. Conversely if both linear tests fail, choose $u\in B_A$ and $v\in B_B$ with both coefficient norms greater than $R$. Use $p=u+v$, $q=v-u$. Report the readings of $v$ on $A$ and those of $u$ on $B$. This allows both explanations and violates the desired diameter bound. On the deleted set use the fault allocation of Section 2. This proves `diameter` and `stability` for every threshold, so no factor is lost in passing to the linear tests.

Each $C_A(R)$ can be tested by maximizing each of the $d$ coefficient functionals and its negative under finitely many linear constraints. If $h(A)<d$, arbitrary multiples of the monic $K_A$ are in the constraint set. If $h(A)\ge d$, the ordinary linear map sending a polynomial to all its measured coefficients on $A$ is injective. It has a linear left inverse. Its rows give finite coefficient bounds by summing the absolute row entries times the associated error limits. The Lean proof constructs the signed channel space explicitly and uses a finite sum of bounds over all spanning subsets as a common radius. Thus a finite uniform diameter exists exactly when the noiseless design permits exact recovery. See `linear_recovery`, `controlled`, `finite_iff` and `noisy_design`. This result concerns feasible-set diameter. It does not choose an estimator or assert that any estimator achieves half that diameter.

## 6. Scope and reproduction

The scalar complement property and stability via quantitative versions are prior results [1–3]. The optimization here concerns stations with coherent signs on finite real Hermite arrays. The exact extremizers, overlap rules, installation costs and noise tests are the subjects of the study. Priority has not been established. Arbitrary complex phases, missing individual Taylor orders inside a jet and correlated scalar error regions would require different arguments.

Two independent checks accompany the proof.

* `shapes.py` enumerates integer partitions at the proposed optimum and one unit below for $1\le d\le12$ and $1\le b\le4$. A subset-sum calculation tests all splits of the smallest surviving sizes, the most vulnerable choice when supports are disjoint. It finds exactly the 71 predicted optimal size multisets across the 48 parameter pairs. A cheaper working array could be enlarged to the tested cost just below optimum. Disjoint supports are most favorable at given sizes.
* `check.py` forms Taylor measurement rows by the binomial formula and uses rational elimination on two copies of the signal coefficients. For prescribed relative signs it compares the rank with the two reach values, each truncated at $d$. It also tests whether the solution space lies in one of the two global-sign subspaces. A real vector space cannot be covered by two proper linear subspaces, as the sum of vectors belonging exclusively to opposite subspaces lies in neither. In 1,200 sampled configurations, 805 allowed only global-sign pairs. The script checks 58 additional capped design instances by integer partitions.

The [audit file](../lean/Audit.lean) lists every named theorem and selected statements. The [Nanoda record](../verification/nanoda.json) gives the independent checker configuration and targets. To reproduce that check, export the listed declarations with `leanexport Main -- <targets>` from the compiled modules, write `proof.ndjson` outside this study, and run `nanoda_bin` there on the recorded configuration.

1. R. Balan, P. G. Casazza and D. Edidin, [On signal reconstruction without phase](https://doi.org/10.1016/j.acha.2005.07.001), Applied and Computational Harmonic Analysis 20 (2006), 345–356.
2. A. S. Bandeira, J. Cahill, D. G. Mixon and A. A. Nelson, [Saving phase: Injectivity and stability for phase retrieval](https://arxiv.org/pdf/1302.4618#page=3), Definition 2 and Theorem 3.
3. R. Alaifari and P. Grohs, [Phase retrieval in the general setting of continuous frames for Banach spaces](https://arxiv.org/abs/1604.03163).
