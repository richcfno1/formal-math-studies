# How much entropy can a union retain?

## Question and answer

Let $F$ be a family of $m>1$ distinct subsets of a finite ground set $I$, closed under binary union. The empty set may be present or absent. Let $X$ and $Y$ be independent uniform draws from $F$. Put

$$
d_i(F)=|\{x\in F:i\in x\}|,\qquad
p_i=d_i(F)/m,\qquad R(F)=\frac{H(X\cup Y)}{\log m}.
$$

The logarithm is natural. The ratio is independent of the base. In [a follow-up to Anthony Quas on MathOverflow](https://mathoverflow.net/questions/437282/entropy-upper-bound-for-the-union-of-uniform-distributions-over-union-closed-fam/437287#comment1127192_437287), Raffaele Scandone suggested that for each fixed frequency cap $u<1$ there might be a factor $v(u)<1$ with

$$
(\forall i,\ p_i\le u)\quad\Longrightarrow\quad R(F)\le v(u)
$$

uniformly in $F$. The distinction between $u$ and $v$ matters. The [original question](https://mathoverflow.net/q/437282) had no frequency cap. [Quas's chain](https://mathoverflow.net/a/437287) already gives ratios tending to one in that setting, with an element common to every set. Adding the empty set to growing chains still allows point frequencies tending to one.

The Lean proofs give the following answers.

1. **Above one half.** For any $u>1/2$ and any $v<1$, there exists $F$ with every $p_i<u$ and $R(F)>v$. Together with $R(F)\le 1$, this proves that the supremum under each such fixed cap is one. The stated proposal for every $u<1$ is false.
2. **At one half.** Fix any $v<1$. If there is any counterexample to Frankl's conjecture, then there is one with $R(F)>v$. Thus it suffices to prove Frankl's conjecture for families satisfying, for example, $R(F)>0.99$. A uniform proportional loss at $u=1/2$ would suffice too. These implications leave Frankl's conjecture and the existence of this loss at one half undecided.

Here Frankl's conjecture asks for some $i$ with $2d_i(F)\ge m$. The usual additional case of a one-member family containing a nonempty set is immediate. The two degenerate families with no nonempty member are excluded. The finite examples embed into subsets of the natural numbers as in the question, by relabeling points. For the converse reduction to finite ground sets, even a finite family of infinite sets has only finitely many point incidence patterns. Keeping one representative per pattern preserves distinct members, unions and the relevant frequencies.

The ratio only compares entropies on a logarithmic scale. It does not bound the additive deficit by a vanishing quantity or imply closeness to uniformity in total variation.

## Counting pairs before estimating entropy

For each subset $z$ of $I$, define $p_z$ here to be the mass of the union at $z$, given by the number of ordered pairs with union $z$ divided by $m^2$. Then

$$
H(X\cup Y)=\sum_z p_z(-\log p_z).
$$

Mass zero contributes zero. Since the union lies in $F$, the usual entropy bound gives $H(X\cup Y)\le\log m$. In [Main](../lean/Main.lean), `unionEntropy_le` proves this directly by applying $\log x\le x-1$ with $x=1/(m p_z)$ where $p_z>0$.

For the lower bound, take $r$ disjoint subfamilies $B_j\subseteq F$ of the same size $M$. Suppose that for $j\ne k$ and every $z$, the rectangle $B_j\times B_k$ contains at most $M^2/Q$ pairs giving union $z$, where $Q$ is a positive integer. Then

$$
m^2 H(X\cup Y)\ \ge\ r(r-1)M^2\log Q. \tag{1}
$$

To see why the global distribution works, write $a_z$ for the count of pairs giving $z$ in one rectangle. If $a_z>0$, then $p_z>0$. Apply $\log(Qp_z)\le Qp_z-1$ and use $a_zQ\le M^2$ to get

$$
a_z\log Q+a_z\ \le\ a_z(-\log p_z)+M^2p_z.
$$

The same inequality holds at $a_z=0$. Sum over $z$ and cancel $M^2$ on both sides. The input rectangles are disjoint, so these lower bounds add, even when their **outputs overlap**. All unused input pairs have nonnegative contributions. This proves (1), formalized as [`entropy_lower`](../lean/Entropy.lean).

## Construction above one half

### Rows and masks

Fix an integer $s\ge2$. Let $J$ be a set of $r=2s$ positions. A nonempty $T\subseteq J$ indexes a layer of rows. A row is a set encoded by membership bits. It contains exactly the markers in $T$. Its data bits are indexed by $(i,U,b)$ where $i\in J$, $U$ is a size-$s$ subset of $J$ called a mask, and $1\le b\le r^2$ indexes repetitions.

| Condition | Bit |
| --- | --- |
| $T\not\subseteq U$ | Forced to one |
| $T\subseteq U$ and $i\in T$ | Free |
| $T\subseteq U$ and $i\notin T$ | Forced to zero |

The Lean ground type also includes masks of other sizes, where all bits are zero. All free choices are independent. Use every row of every nonempty layer. Markers separate the layers. A union of rows in layers $T,V$ is in the layer $T\cup V$. Indeed, if the new label leaves the mask, an input already forced a one. If it stays inside, only positions in the new label could have contributed a one. See [Layers](../lean/Layers.lean).

### The sizes and frequencies

A layer with $t=|T|$ has $r^2 f(t)$ free bits, where

$$
f(t)=t\binom{r-t}{s}.
$$

The binomial counts complements of masks containing $T$. The value is zero when the complement cannot fit. For positive terms, the comparison of successive terms comes from $(t+1)(s-t)\le t(2s-t)$ for $t\ge1$, strict at $t=1$. Hence the singleton layers have width $L=r^2\binom{r-1}{s-1}\ge r^2$ and every larger label has width at most $L-r^2$. Write $M=2^L$. All other layers combined have at most $2^r 2^{L-r^2}<M$ rows. In particular,

$$
rM\le m\le (r+1)M.
$$

A data bit can occur in the $s$ singleton layers outside $U$ and in at most one more singleton layer where it is free. Markers occur in only one singleton layer. Counting the other layers pessimistically gives $d_i(F)\le(s+2)M$ for every ground point. Notice also that a valid bit with $i\in U$ occurs in $(s+1/2)M$ singleton rows alone, more than half of $m$. This last observation explains why the example is compatible with Frankl's conjecture.

### Bits retained by a union

In two distinct singleton layers, the two sets of free bits are disjoint. For their union the number of free bits is

$$
D=2r^2\binom{r-2}{s-2},\qquad (r-1)D=(r-2)L.
$$

Each of these $D$ bits is copied from exactly one input. Fixing the union determines them, leaving at most $2^{2L-D}$ possible input pairs. The formal injection in [PairCount](../lean/PairCount.lean) records the residual choices. Use (1) with $Q=2^D$. Since $\log(r+1)\le r\log 2$ and $L\ge r^2$, this gives

$$
R(F)\ge \frac{r^2(r-2)}{(r+1)^3}\ge 1-\frac5r.
$$

The last comparison follows by expansion. The [finite result](../lean/Above.lean), `finite_example`, gives both estimates on one family,

$$
\forall i,\quad p_i\le\frac{s+2}{2s},\qquad R(F)\ge 1-\frac{5}{2s}.
$$

For instance $s=251$ gives $p_i\le253/502<0.51$ and $R(F)\ge497/502>0.99$. Taking $s$ sufficiently large for both requested margins proves `capped_counterexample` and `no_uniform_loss`.

## Equal frequencies and transitive symmetry

A stronger construction keeps only coordinates $(i,U,b)$ with $|U|=s$ and $i\in U$, dropping the markers as well. Denote this projection by $\pi$ and take the **set** of projected rows, removing duplicates. It is still union-closed since $\pi(x\cup y)=\pi(x)\cup\pi(y)$.

1. **Size and disjointness.** Every free bit survives, so $\pi$ is injective on each fixed layer. Distinct singleton layers remain disjoint. For positions $j\ne l$, take an $s$-set $U$ containing $j$ and missing $l$, and an $i\in U$ different from $j$. A bit at $(i,U)$ is off throughout layer $\{j\}$ and on throughout layer $\{l\}$. Thus the projected family still has at least $rM$ rows. Its size and individual degrees cannot increase.
2. **Entropy.** Every pair from two specified singleton layers has its union in a single known layer. Projection is injective on that layer, so specifying the projected union still leaves at most $M^2/2^D$ input pairs in the rectangle. The same estimate (1) applies to the uniform law on the set of projected rows. This argument avoids assuming that the projection of the original uniform law is uniform.
3. **Strict majority.** Every retained point occurs in the $s$ singleton layers outside its mask and in half of the layer indexed by its own $i$. Its degree is at least $(s+1/2)M$, while the total size is strictly less than $(2s+1)M$.
4. **Symmetry and separation.** Any pointed mask $(i,U)$ can be sent to any other by a permutation of $J$. An independent permutation of the repetition indices moves the final component $b$. These operations permute the family, proving point transitivity and hence identical frequencies. For distinct points with masks $U,V$, a label in $V\setminus U$ forces the first bit on while allowing the second to stay off. For equal masks use the first point's own layer and choose just its bit among the free bits. Thus all incidence columns are distinct.

In [`transitive_counterexample`](../lean/Symmetric.lean), the common frequency satisfies $1/2<p_i<u$ for every point while $R(F)>v$. The same numerical example at $s=251$ now works with the common frequency in $(0.50,0.51)$. This is an existence theorem about symmetric examples. [Aaronson, Ellis and Leader](https://doi.org/10.37236/9956) studied Frankl's bound for the special class generated by cyclic translates of one set.

## Reduction at one half

Assume now that $C$ is a counterexample to Frankl, of size $c>1$. Every old point $a$ satisfies $2d_a(C)<c$. We want to retain almost a full input's entropy while keeping **strict** inequality at every new point. The preceding construction would lose that strict inequality.

Fix $v<1$. Choose a large even $w\ge2$ so that $r=wc+1=2s+1$ satisfies $\max(v,1/2)<1-1/r$. Use $r$ positions $J$ again. Each of two systems consists of families $D_T$ indexed by subsets $T$ of $J$. The properties in [`System`](../lean/Systems.lean) are

- all singleton layers have the same positive size $b$, and every layer with $|T|\ge2$ has size at most $b$,
- $x\in D_T$ and $y\in D_V$ imply $x\cup y\in D_{T\cup V}$,
- every point $a$ has $2\sum_{j\in J}d_a(D_{\{j\}})<rb$.

In the final family only nonempty labels are used. A product of families here means independent choices on disjoint copies of the ground set. A point's frequency in a product is its frequency in the corresponding factor.

### A system that retains information

For $A_T$, use a block for each $(i,U)$ with $i\in J$ and $|U|=s+1$. Replace the three bit choices of the previous construction by three families on a fresh copy of the ground of $C$.

| Condition | Allowed subsets of this block |
| --- | --- |
| $T\not\subseteq U$ | Only the full ground set |
| $T\subseteq U$ and $i\in T$ | Any member of $C$ |
| $T\subseteq U$ and $i\notin T$ | Only the empty set |

Wrong-size masks are inert. The union rule uses closure of $C$ when both inputs range over $C$. In each block, across singleton layers a point is present with probability one at $s$ positions, with its old probability at at most one other position, and with zero probability elsewhere. The sum of probabilities is at most $s+d_a(C)/c<r/2$.

Now $f(t)=t\binom{r-t}{s}$ counts the blocks ranging over $C$. The odd number of positions ensures $f(1)=f(2)=\binom{2s}{s}$. For $t\ge1$ the count is nonincreasing, by $(t+1)(s+1-t)\le t(2s+1-t)$ whenever the next term is positive. The singleton size is $N=c^{f(1)}>1$.

For different singleton inputs no block ranges over $C$ on both sides. Each block ranging over $C$ in their output copies one input exactly. A specified output therefore fixes $f(2)=f(1)$ of the $2f(1)$ choices. At most $N$ pairs out of $N^2$ give that output. This is `Preserves` in [Payload](../lean/Payload.lean). Equal widths are useful for retaining entropy, but no longer make the extra layers small.

### A system that controls the extra layers

Choose a point used in $C$, possible since $c>1$. Split $C$ according to its absence or presence into $C_0,C_1$, of sizes $c-d$ and $d$ with $0<d<c-d$. Fix $S\subset J$ of size $wd$. For each permutation $e$ of $J$, take one block of $B_T$, using $C_1$ when $e(T)$ meets $S$ and $C_0$ otherwise. Presence of the pivot in a union is the logical OR of its presence in the inputs, giving the union rule.

By permutation symmetry all singleton layers have one size $M$. They are pairwise disjoint, because two positions can be sent to opposite sides of $S$. Enlarging a singleton label to any larger label replaces some factors of size $c-d$ by factors of size $d$, and never the reverse. At least one replacement is strict by the same separation argument. This gives `Suppresses` in [Auxiliary](../lean/Auxiliary.lean). Joining two singleton rows shows $M>1$.

For each fixed permutation and old point $a$, its probabilities across singleton layers sum to

$$
wd\,\frac{d_a(C_1)}d+(w(c-d)+1)\frac{d_a(C_0)}{c-d}
\le w d_a(C)+1 < r/2.
$$

The last step uses $2d_a(C)\le c-1$ and $w\ge2$. This construction avoids adding marker points with uncontrolled frequencies.

### Two exponents

For positive integers $t,k$, take all rows from the layers $A_T^t\times B_T^k$ with $T\ne\varnothing$, using the same label in all factors. Write

$$
Z=N^t M^k,\qquad E=2^r N^t(M-1)^k.
$$

The disjoint singleton layers contribute $rZ$ rows. Even counting the rest with multiplicity gives at most $E$ additional rows. Thus $rZ\le m\le rZ+E$. For a point in an $A$ factor the deficit of twice its singleton degree from $rZ$ is at least $Z/N$, by the original strict integer inequality and the product counts. For a $B$ factor it is at least $Z/M$. In particular $2ENM<Z$ suffices to keep every degree strictly below $m/2$, even if every extra row contains the point.

For a pair of different singleton layers, fixing the union leaves at most $N^t M^{2k}=Z^2/N^t$ pairs. Apply (1) with singleton size $Z$ and $Q=N^t$. It gives

$$
R(F)\ge\frac{r(r-1)}{(r+E/Z)^2}\cdot
\frac{t\log N}{\log(rZ+E)}.
$$

To make the choices finite, put $v'=\max(v,1/2)$ and choose $\delta>0$ small enough that $2\delta NM<1$ and $v'(r+\delta)^2(1+\delta)<r(r-1)$. First take $k$ large enough that $E/Z=2^r(1-1/M)^k<\delta$. Then take $t$ large enough that $\log((r+\delta)M^k)\le\delta t\log N$. The displayed bound is now strictly larger than $v$. The two choices are proved in [Limit](../lean/Limit.lean) and applied in [Almost](../lean/Almost.lean).

[Main](../lean/Main.lean) packages this as `amplify_counterexample`. Taking its contrapositive gives the hard direction of `frankl_iff_high`. The other implication is restriction to a subclass. The one-way implication `UniformLoss.frankl` follows because a counterexample at strict frequency below one half would contradict any proposed uniform loss at a cap of at least one half.

## Context and audit

- [Bruhn and Schaudt, Section 1](https://arxiv.org/pdf/1309.3297#page=1) give the conventional Frankl problem. [Jahangiri, Lemma 2](https://arxiv.org/pdf/2612.17059#page=3) discusses a related additive deficit. The difference between additive and proportional loss matters when $m$ grows.
- The use of products and permutations is related to Mira's notes [on nonattainment](https://github.com/Mira-Cult/math/blob/main/notes/combinatorics/union-closed-families/manuscripts/nonattainment.md) and [on two random families](https://github.com/Mira-Cult/math/blob/main/notes/combinatorics/union-closed-families/manuscripts/random-families.md), and to [a separate study of strict majorities](https://github.com/richcfno1/formal-math-studies/pull/136). No other study is imported.
- The Lean hypotheses $s\ge2$, $r\ge3$ in the odd construction, and $M>1$ where powers of $M-1$ are estimated rule out problematic natural subtractions. Mask counts use complements, so a label too large for a mask has zero free blocks. All normalized frequencies and entropy comparisons in the results have $m>1$ and $\log m>0$.
- [Audit](../lean/Audit.lean) checks the ordered pair counts $3$ and $1$ on the one-point cube, the sizes $L=48$ and $D=32$ at $s=2$, and the specialization to $v=99/100$. The hypothesis that a Frankl counterexample exists occurs only in implications. The explicit even construction has no such hypothesis.
