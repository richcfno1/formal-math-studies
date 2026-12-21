# How often can closure force a missing point?

## 1. A test on the Boolean cube

Let $C$ be an extensive, monotone, idempotent map on the subsets of a finite set $V$ of size $n$. Let $F$ be its fixed sets. Equivalently, $F$ is intersection closed and contains $V$. In that description $C(s)$ is the intersection of the rows containing $s$. For $j\in V$ put

$$
E_j=\{t\subseteq V\setminus\{j\}: j\in C(t)\},\qquad
q_j=|E_j|/2^{n-1}.
$$

A probability $q_j$ uses independent fair bits on the other points. Row frequencies in $F$ generally use a different measure.

**Theorem.** Suppose $q_j\le 1/2$ for every $j$. For any nonnegative function $a$ on the cube with $a(t)\le a(s)$ whenever $s\subseteq t$,

$$
\sum_{x\in F}a(x)(2|x|-n)\le 0.
$$

In particular, one can keep just the closed rows belonging to a downset by taking its indicator. The condition on $q_j$ is still tested with the original $C$. For constant weight one, counting incidences shows that some point has frequency at most one half if $V$ is nonempty. The hypothesis implies $C(\varnothing)=\varnothing$, since a point in that closure would have $q_j=1$.

The stronger signed bound proved below is

$$
\sum_{x\in F}a(x)(2|x|-n)\le \sum_{j\in V}(2q_j-1)G_j. \tag{1}
$$

Each $G_j$ is a nonnegative mass determined by an arbitrary order on $V$. Lean clears the common denominator and takes the slice size to be one for $n=0$. Both sides then vanish.

## 2. A weighted boundary inequality

Let $E$ be an increasing event on a finite Boolean cube. At $s\in E$ write $k(s)$ for the number of positions $i\in s$ with $s-i\notin E$. Here $s-i$ denotes deletion and $s+i$ denotes insertion. Define $L(k)=k+\mathbf 1_{k>0}$. With $p$ the uniform density of $E$, every nonnegative decreasing weight $w$ satisfies

$$
\sum_{s\in E}w(s)L(k(s))\ge 4(1-p)\sum_{s\in E}w(s). \tag{2}
$$

To prove this, split on one coordinate. In the two layers let the densities be $p_0\le p_1$ and the weight sums on the event be $W_0,W_1$. If at least two coordinates remain, a split exists with $p_1-p_0\le 1/2$. Indeed the gaps of any two different coordinates sum to at most one. On each two-dimensional face the sum of the two layer differences equals the difference of the values at the top and bottom corners. Average over the other coordinates.

Apply induction in both layers. For rows in the upper event whose lower partners are outside the event, the split position is an additional pivot. Each such row contributes at least its weight in addition to the slice estimates. Their total weight $D$ is nonnegative and at least $W_1-W_0$ by the decrease of $w$ on the paired rows. The extra amount needed for (2) is

$$
2(p_1-p_0)(W_1-W_0)\le D.
$$

For zero or one remaining coordinate, the only nonconstant increasing event is the upper singleton of a one-dimensional cube. Its unique pivot costs two, giving equality.

For constant weights one may deduce (2) from [Kahn and Park, Theorem 1.1](https://arxiv.org/pdf/1909.04274#page=1) by $L(k)\ge 2k^{\log_2(3/2)}$ for integer $k\ge 0$. The inequality agrees at $k=1,2$ and follows thereafter from concavity. The weighted step needs care. For example, let $E$ mean that bit zero is one or that bits one through four are all one. The average toll on its 17 rows is $35/17$. Restriction to the downset where bit one is zero drops the average to $2$. Thus conditioning on such a downset can lower the average toll.

## 3. Expanding a row into the cube

Fix an order. For $s\subseteq V$ define the flags, the expanded weight and the marked mass by

$$
U(s)=\{j:j\in C(s_{<j}\cup C(s)_{>j})\},\qquad
w(s)=a(C(s))2^{-|U(s)|},\qquad
G_j=\sum_{s:j\in U(s)}w(s).
$$

Monotonicity gives $U(s)\subseteq U(t)$ for $s\subseteq t$, so $w$ decreases. Also $U(s)\subseteq C(s)$ by idempotence. For $j\notin s$, the input to the closure in the flag test contains $s$, so $j\in U(s)$ exactly when $j\in C(s)$.

Start with a closed row $x$ of mass $a(x)$ and generate $s$ in order. At position $j$, use $s_{<j}\cup x_{>j}$ for the flag test. If flagged, toss a fair bit. Otherwise copy $x_j$. Every generated $s$ is contained in $x$, so $C(s)\subseteq x$. If $x\setminus C(s)$ were nonempty, its greatest position would have all later input bits in $C(s)$. Its flag test would fail and it would have been copied into $s$, a contradiction. Conversely, starting from $x=C(s)$ gives the path to $s$ positive probability since every missing position of $x$ is flagged. The probability is $2^{-|U(s)|}$.

The mass at all outputs with closure $x$ therefore sums to $a(x)$. At a flagged position, exactly half the mass is missing the bit. Thus

$$
G_j=2\sum_{t\in E_j} w(t).
$$

Pairing rows that differ at $i$ gives the identity

$$
\sum_{x\in F}a(x)(2|x|-n)
=\sum_j G_j-\sum_s\sum_{i\in s}\bigl(w(s-i)-w(s)\bigr). \tag{3}
$$

Indeed each missing bit acquired in forming the closure adds two to the signed size, and the signed size before closure gives the negative double sum.

## 4. Accounting for lost flags

On the deletion of $i$ from $s$, write $B=U(s)\setminus U(s-i)$. Assign a coefficient of one to the greatest member of $B$, two to each other member, and zero elsewhere. For $B$ empty all coefficients vanish. For $d=|B|>0$ the total is $2d-1\le 2^d-1$. Multiplication by $w(s)$ gives at most $w(s-i)-w(s)$ because $a$ decreases. Let $P_j(s)$ be the sum of the coefficients assigned to $j$ over all deletions from $s$.

A deletion that loses its own flag at $j$ must also lose a later flag. The earlier input bits for the test at $j$ stay fixed. Some later $k$ must therefore leave the closure. Since $k\ne j$, it was missing from the original row and hence was flagged. It loses its flag as well. In particular the coefficient for $j$ on such an edge is two.

Write $u=t+j$ for $j\notin t$ and let $b_j(s)$ indicate $j\in U(s)$. We claim

$$
\mathbf 1_{t\in E_j} w(t)L(k(t))+2w(u)b_j(u)
\le w(t)P_j(t)+w(u)P_j(u)+2w(t)b_j(t), \tag{4}
$$

where the pivots are for $E_j$.

* If $t\notin E_j$, a flag at $j$ in $u$ is lost on deleting $j$ itself, giving coefficient two.
* If $t\in E_j$, both rows have the flag and each pivot at $t$ loses it. This gives $P_j(t)\ge k(t)$. If $k(t)=0$, monotonicity of $w$ suffices. If the flag sets differ then $w(u)\le w(t)/2$, which covers the extra unit in $L$.
* In the remaining case choose a pivot $i$ at $t$. The equal flag sets give equal weights since $C(t)=C(u)$. If $u-i$ loses the flag at $j$, its deletion edge gives the extra unit. Otherwise deleting $j$ from $u-i$ loses its own flag, since $t-i$ is outside the event. It loses a later flag too. This later flag was in $U(u)=U(t)$ and is absent from $U(t-i)$. Thus deleting $i$ at $t$ gives coefficient two at $j$.

Sum (4) over $t$. The terms involving $b_j$ cancel by the fair bit identity. Apply (2) to $E_j$ and then sum over $j$ to obtain

$$
\sum_j 2(1-q_j)G_j
\le \sum_j\sum_s w(s)P_j(s)
\le \sum_s\sum_{i\in s}(w(s-i)-w(s)).
$$

Substitution in (3) proves (1).

## 5. Stability under adjoining rows and outside coordinates

Let $H$ be any intersection-closed family on $V$ with $x\cap y\in H$ for $x\in H$ and $y\in F$. It may lack a top row. Consider the closure

$$
D(s)=C(s)\cap\bigcap_{\substack{x\in H\\s\subseteq x}}x.
$$

It is the closure of $F\cup H$ and has $D(s)\subseteq C(s)$, so every forcing probability can only decrease. Take $a$ to be the indicator of the downset generated by $H$. This retains exactly $H$ among the fixed sets of $D$. Indeed every member of $H$ is retained, and any retained fixed set is an intersection of $C(s)$ with a nonempty collection of members of $H$. The intersection and stability assumptions put it in $H$. The weighted theorem now gives

$$
2\sum_{x\in H}|x|\le n|H|. \tag{5}
$$

Any list of such families satisfies the sum of (5), even with repetitions. If $n>0$, some point belongs to at most half the rows of the entire list counted with multiplicity. This is the statement of the Lean result on indexed slices.

For the union-closed interpretation, take $\mathcal A=\{V\setminus y:y\in F\}$. Let $\mathcal B$ be a finite union-closed family containing $\mathcal A$, possibly on a larger ground set. For each outside pattern $b$, take the family $H_b$ of complements in $V$ of the inside parts of rows with that pattern. Unions within the pattern give intersection closure, and unions with $\mathcal A$ give stability under $F$. Every original row occurs once in the indexed count. Complementing inside $V$ shows that some point of $V$ occurs in at least half of $\mathcal B$. This supplies uniform point weights in [Poonen's test as stated by Pulaj, Theorem 1](https://arxiv.org/pdf/1702.05947#page=4). The translation to complements is an interpretation of the formal slice theorem.

A direct way to check the hypothesis on the union side is to sample a fair random subset of $V\setminus\{j\}$ and add $j$. The probability that the resulting set contains some member of $\mathcal A$ containing $j$ must be at least one half. This is exactly $1-q_j$ by complementation.

## 6. A separate identity for a rule table

Let $A$ be any monotone set map and write $J(Z)=A(Z)\setminus Z$ for the missing consequences. Let $M$ consist of the rows with $J(Z)=\varnothing$. A deletion of $k\in Z$ is called safe when $A(Z-k)\subseteq Z$. Write $d(Z)$ for the number of safe deletions. Then

$$
n|M|-2\sum_{X\in M}|X|
=\sum_{Z\notin M}d(Z)-|\{T:|J(T)|=1\}|.
$$

Count the pairs $(Z,k)$ by $T=Z-k$. The allowed missing points $k$ satisfy $J(T)\subseteq\{k\}$. The count is $n-|T|$ on a model, one on a row with one missing consequence, and zero otherwise. Counting by $Z$ gives all $|Z|$ deletions for a model by monotonicity. Removing these terms proves the identity.

Consequently it suffices for each row with a single missing consequence to admit at least one safe deletion. A global sufficient condition is that for each $j$ there is a point common to all rows with $j\in J(Z)$. Delete that point when $j$ is the sole missing consequence. Monotonicity prevents new consequences outside $Z$.

For one-step implications with a common premise point per head, average rarity already follows from the proof of [Lozin and Zamaraev, Theorem 4, pp. 6–7](https://wrap.warwick.ac.uk/id/eprint/180696/1/1-s2.0-S0097316523000869-main.pdf#page=6). In particular one nonempty premise per head suffices. See [Hachimori and Kashiwabara, Conjecture 6.1](https://arxiv.org/pdf/2511.19833#page=13) and [Kashiwabara's Lean development](https://github.com/kashiwabarakenji/dr1nds/blob/6882db68062a9ec38cadbe74689742482af086a9/Dr1nds/Induction/Main.lean). The present count works for a one-step rule operator because it does not use idempotence.

## 7. Examples and limits

The following calculations illustrate the hypotheses independently of the Lean proofs.

* In the chain with rules $c\to b$ and $b\to a$, the closed rows are the initial segments. The full probability for $a$ is $3/4$. The common-premise test applies.
* Conversely, on $\{r,a,b,c,t\}$ use $ab,ac,bc\to r$, $rt\to a,b,c$ and $abc\to t$. Here concatenation denotes a set and each of the first three pairs suffices. The respective probabilities for $r,a,b,c,t$ are $1/2,5/16,5/16,5/16,1/8$. The 16 closed rows have total size 31. Every single point is closed, and the closures of the three pairs add only $r$. In any equivalent implication table each pair must itself force $r$ at the first step, ruling out a common premise point. No point can always be deleted, since deleting any point from the full set gives a nonclosed row.
* The probability test can fail if only direct rule applications are counted. Take two disjoint chains of length six, with each successor implying its predecessor. Add a point $r$ forced by the two lowest positions together in either chain. Each direct probability is at most $1/2$, with $7/16$ for $r$. The full probability for $r$ is $1-2^{-10}$. With $r$ present there are 49 rows of mean size seven. Without it there are four rows of mean size one. Thus the signed sum is $49-44=5$ on thirteen points. This invalidates the one-step replacement in the average-size claim.

### A product example

Take $F_1=\{b,bc,abc\}$ and $F_2=\{a,ac,abc\}$. Each has a constant point. For their family of pairwise intersections the only absent row is $ab$, so the only nonzero probability is $q_c=1/4$. The signed sum is $-1$, while (1) gives the upper bound $-1/2$ since only $c$ can be flagged and $G_c=1$ for constant weight one. On $r\ge 1$ disjoint copies the closure acts separately in each block. The probabilities are unchanged, the signed sum is $-r7^{r-1}$ and the bound is $-r7^{r-1}/2$. These are statements about the intersection family once identified. They do not lower-bound its cardinality without that information.

The criterion gives no universal guarantee that a suitable nonempty block exists. For example, if the only closed sets are the empty and full sets on three points, all three probabilities are $3/4$, and each point still has frequency exactly one half.

## 8. Counting intersections from two flag tables

For two closure operators $C_1,C_2$ on the same ordered set, let $F_1,F_2$ be their closed families and let $D$ consist of all $x\cap y$ with $x\in F_1,y\in F_2$. Write $U_1,U_2$ for the two flag sets of Section 3. The following sum uses only the two input tables.

$$
\max(|F_1|,|F_2|)\le B=\sum_{s\subseteq V}2^{-|U_1(s)\cap U_2(s)|}\le |D|.
$$

Indeed the pointwise intersection $J(s)=C_1(s)\cap C_2(s)$ is a closure operator with fixed family $D$. Monotonicity gives $U_J(s)\subseteq U_1(s)\cap U_2(s)$. The unweighted mass identity in Section 3 for these three operators gives both inequalities.

Suppose each closed set of each operator has a least generator, meaning a subset generating the set that is contained in every subset generating it. For either operator $C$ with flags $U$, we then have

$$
j\in U(s)\quad\Longleftrightarrow\quad j\in C(s-j).
$$

The reverse direction follows from monotonicity. A flag implies $j\in C(C(s)-j)$, so $C(s)-j$ still generates $C(s)$. The least generator is contained in both $s$ and $C(s)-j$, and hence in $s-j$. This proves the forward direction. Under the two least-generator hypotheses, a common flag therefore belongs to $J(s-j)$ and is a flag for $J$. Thus $B=|D|$ for every order.

For a concrete calculation, suppose the only common flag is $c$, present exactly when $s$ contains two distinct points $a,b$. Three quarters of the rows contribute one each and the rest contribute one half. Lean proves $8B=7\cdot 2^n$ under that flag hypothesis. In the three-point product example of Section 7, $F_1$ always flags $b$ and flags $c$ precisely in the presence of $a$. The rule for $F_2$ exchanges $a,b$. Both have least generators, so this gives the exact count seven from the two inputs. The verification of the flag hypothesis on these specific rows is a hand calculation. For independent products the flag sets decompose on the blocks, so the bound multiplies.

The least-generator condition has a role. On a two-by-two grid take all unions of whole rows on one side and all unions of whole columns on the other. For the singleton consisting of the first point, each input has a later point in its closure that forces the first point back. In the joint closure this singleton and the empty set are both closed. The two input flags therefore overcount by at least one flag on this subset for every order, making the upper inequality strict.
