# From 5/48 to one tenth

This completes the proof of [the main bound](main.md). The core argument is that equality in the edge estimates from the first layer would require many four-element fibres of the same shape. The two slices of a union-closed family cannot realize the required column counts.

## 1. What remains after dropping the first column

Retain the notation of Sections 4–6 of [main.md](main.md), in particular $n\ge7$, $W=V-j$, $N=2^{n-1}$, $R,B\subseteq 2^W$, $r=|R|$, $b=|B|$ and $U=\uparrow B$. We have $b\le r$ and $R\vee B\subseteq B$, where $\vee$ means all pairwise unions. The uniform measure $\mu$ below always uses the full $2^W$ as its sample space.

Write $S=S_W$ and set

$$
 r_* = r+\frac{8n-5}{24},\qquad
 \eta=-\frac{S(R)+S(B)}N\ge0.
$$

The last row of the table in Section 5 gives

$$
 S(B)+\eta N+2r_*\le N/4.
$$

We prove $r_*+b<N/5$. Since $r+b\ge m-1$, this implies

$$
 \boxed{120m+40n<12\cdot2^n+145.}
$$

If $r_*+b\ge N/5$, put

$$
 v=\mu(U),\quad \ell=1/3-v>0,\quad
 \beta=b/N,\quad \delta=S(B)/N-2\beta+v/2,\quad
 \epsilon=5/12-2(r_*+b)/N.
$$

Substitution and $b\le r_*$ give

$$
 \eta+\ell/2+\delta\le\epsilon\le 1/60,\qquad
 \beta\le5/48-\epsilon/4. \tag{A}
$$

## 2. Two sources of slack

Use the fibres of Section 4. For $y\in U$ put $D(y)=D_{I(y)}$, $M(y)=|D(y)|$, $V_k=\{y\in U:M(y)\le k\}$. Each $V_k$ is upper, because $D(y)$ shrinks as $y$ increases. A **square** means that $D(y)=2^A$ for some two-point set $A\subseteq W$. Its two free coordinates are the elements of $A$. Define

$$
 p=\mu(V_2),\quad q=\mu(V_3),\quad t=q-p,\quad
 s=\mu(\{y\in U:D(y)\text{ is a square}\}),\quad h=v-q-s.
$$

For a downset $D$ of size $M>0$, let $e$ count its internal edges and put $C(D)=1/2-2e/M^2$. By (8) of the main note, $C(D)\ge0$ and $C(D)\ge1/4-1/M$.

* At $M=3$ there are two edges and $C=1/18$.
* A four-member downset containing a two-element set is a square. Otherwise it consists of the empty set and three singletons, so $C=1/8$.
* For $M=5,6$, the integer bound $8e\le4M+M^2$ gives $e\le5,7$ respectively, hence $C\ge1/10$. For $M\ge7$, use $1/4-1/M>1/10$.

Let $H$ be the sum of $C(D(y))/N$ over the part of measure $h$. Then

$$
 H\ge h/10,\qquad H\ge v/4+p/4+t/12-\beta. \tag{B}
$$

For the second inequality, sum $1/M(y)$ over $U$ to get $b$. This summand is at least $1/2$ on $V_2$, equals $1/3$ on $V_3\setminus V_2$ and equals $1/4$ on squares. Elsewhere it is at least $1/4-C$. See [Shape.lean](../lean/Shape.lean).

Let $L(z)=Q(z)-2z$. By (4) in the main note $L\ge0$ up to $1/3$. Then

$$
 \delta\ge t/18+H+L(p)/6+L(q)/12. \tag{C}
$$

Indeed, the identity behind (7) gives

$$
 N\delta=\sum_{y\in U}C(D(y))+
   \sum_{y\in U} \frac{2|y|-|W|-2}{M(y)}.
$$

In the last sum split the weight as

$$
 \frac1M=\frac{[M\le2]}6+\frac{[M\le3]}{12}
       +\frac1{\max(4,M)}+\frac{[M=1]}2.
$$

The last two terms give a nonnegative contribution by the same increasing-weight argument as in Section 4. The first two give the profile terms of (C) by (3). See [Cuts.lean](../lean/Cuts.lean) and [Slack.lean](../lean/Slack.lean).

## 3. Counting the squares

We show

$$
 s\ge 1/6+9p+10\eta. \tag{D}
$$

By (A), (C) and the second bound in (B),

$$
 1/30\ge3\epsilon/4+1/48\ge5q/36+p/9+L(p)/6+L(q)/12.
$$

Hence $q\le6/25$. We use $Q(z)\ge1/2$ on $[1/6,1/3]$, which follows from $Q(z)=z+Q(2z)/2$ and $Q(2z)=Q(1-2z)\ge1-2z$. If $q\ge1/6$, the right side above is at least $1/24-q/36>1/30$. Therefore $p\le q<1/6$.

The profile recursion also gives $Q(z)\ge(j+2)z$ when $2^j z\le1/3$. In particular $L(p)\ge p$, $L(q)\ge q$. By (A) and (C),

$$
 1/60\ge(q-p)/18+L(p)/6+L(q)/12\ge q/18+L(q)/12\ge5q/36.
$$

Thus $q\le3/25<1/8$. If $q\ge1/12$, use $Q(q)=3q+Q(1-8q)/8\ge q+1/4$. The same display yields $1/60\ge1/48-q/36$, impossible. Hence $q<1/12$.

For $0\le z\le1/12$ we have $L(z)\ge\min(4z,1/12)$. The three pieces are as follows.

| Range | Estimate |
| --- | --- |
| $[0,1/48]$ | $Q(z)\ge6z$ |
| $[1/48,1/24]$ | $Q(z)=3z+Q(8z)/8\ge3z+1/16$ |
| $[1/24,1/12]$ | $Q(z)\ge4z$ |

Now $1/60\ge L(p)/6+L(q)/12\ge\min(4p,1/12)/4$, so $p\le1/60$ and $L(p)\ge4p$.

Use $s=1/3-\ell-q-h$ and the first bound in (B), together with (A) and (C), to obtain

$$
 s\ge1/6+10\eta+55p/9+5L(q)/6-4q/9.
$$

On the first piece of the table, $5L(q)/6-4q/9\ge26q/9\ge26p/9$. On each of the other two pieces the same expression is at least $11/216>26/540\ge26p/9$. This proves (D). The arithmetic in [ShapeProfile.lean](../lean/ShapeProfile.lean) and [Slack.lean](../lean/Slack.lean) retains a factor of $N$ throughout.

## 4. A common free coordinate

For upper families $E,F$, [Harris's inequality](https://www.uvm.edu/~mrombach/373_rombach_week13.pdf#page=1) gives $\mu(E\cap F)\ge\mu(E)\mu(F)$. In [SquareHarris.lean](../lean/SquareHarris.lean) we prove this by induction. Given sectional densities $e_1\ge e_0$ and $f_1\ge f_0$, using the inequality in the two sections gives an excess of at least $(e_1-e_0)(f_1-f_0)/4$ over the desired product.

For $J\subseteq W$ divide the square points $y$ into those whose free pair meets $J$ and all others. Denote the two measures by $a$ and $s-a$. Take the upward closure of each part and add $V_2$ to both. Their intersection is exactly $V_2$. Indeed, above both parts, $D(y)$ is contained in two different squares, whose intersection has at most two members. Harris's inequality now yields

$$
 (a+p)(s-a+p)\le p.
$$

The value of $a$ cannot lie in $[1/18,s-1/18]$. By concavity in $a$ and (D), the product there is at least

$$
 (1/18+p)(1/9+10p)>p,
$$

since $10p^2-p/3+1/162$ has negative discriminant. Consequently for some single coordinate $i$ the measure $a$ of the square points with $i$ free exceeds $s-1/18$. Otherwise each singleton would give less than $1/18$. Adding the coordinates successively, the first total to reach $1/18$ would be less than $1/9\le s-1/18$, a contradiction. See [SquareClass.lean](../lean/SquareClass.lean).

## 5. The two counts in this column

Let $r_i,b_i$ count rows containing $i$ in $R,B$ respectively. Each fibre of the group selected in Section 4 contains four points and has a largest original row missing $i$. Thus

$$
 b_i\le b-aN/4.
$$

The signed sum in each remaining column is nonpositive and these sums total $-\eta N$. In particular $2(r_i+b_i)-(r+b)\ge-\eta N$. By $b\le r$ we get $r_i/N\ge a/4-\eta/2$.

Let $T_i$ be the upward closure of the rows of $R$ containing $i$. Let $E$ be the upward closure of the chosen group with $V_2$ adjoined. We claim $E\cap T_i\subseteq V_2$. If $y$ is above the group, then $y\in U$ and $D(y)$ lies inside a square with $i$ free. If also $y\in T_i$, it contains a row of $R$ through $i$. Joining that row to a row of $B$ inside $y$ gives a row of $B$ through $i$ inside $y$ by $R\vee B\subseteq B$. Hence $i\in I(y)$ and no member of $D(y)$ can contain $i$. At most two members of the square remain.

A second application of Harris's inequality gives

$$
 p\ge\mu(E)\mu(T_i)\ge(a+p)r_i/N\ge(a+p)(a/4-\eta/2).
$$

But $a>s-1/18\ge1/9+9p+10\eta$. Therefore

$$
 p\ge(1/9+10p)(1/9+9p)/4>p,
$$

where the last inequality holds because $90p^2-17p/9+1/81$ has negative discriminant. This contradiction proves the claimed bound. The two column counts are formalized in [ColumnBudget.lean](../lean/ColumnBudget.lean) and [SquareCut.lean](../lean/SquareCut.lean), and the final substitution is in [Main.lean](../lean/Main.lean).

## 6. Supplementary pair calculation

**Scope.** Sections 1–5 complete the Lean proof at $1/10$. The following calculation investigates $d=39/400$ by keeping track of the two varying coordinates in a fibre, even when only three residues occur. Under the same assumptions on $F$, with every point in strictly fewer than half of the rows, the proposed strengthening is

$$
 m+\frac{8n-29}{24}<d\,2^n. \tag{P1}
$$

It would imply the half-frequency conclusion at density $9.75\%$ because $n\ge7$ for a scarce family with a nonempty row. The supplement derives (P1) using a paper argument and an [integer interval search](../scripts/check_pairs.py). The pair concentration lemma and the conditional cubic estimate below have Lean proofs. The entire derivation of (P1) has yet to be formalized.

### 6.1. The first layer

Keep the notation of Section 1, including $r_*=r+(8n-5)/24$ and $N=2^{n-1}$. Set $\eta_i=(r+b-2r_i-2b_i)/N$ for each $i\in W$. Since removing the empty set leaves each column sum nonpositive, $\eta_i\ge0$ and $\eta=\sum_i\eta_i$. If (P1) failed, we would have $r_*+b\ge m+(8n-29)/24\ge2dN$. Use the definitions of $v,\ell,\beta,\delta,\epsilon$ from Section 1. The calculation of (A) gives

$$
 \eta+\ell/2+\delta\le\epsilon\le E:=5/12-4d=2/75,\qquad
 \beta\le 5/48-\epsilon/4. \tag{P2}
$$

Here the estimate for $S_W(R)$ in the last row of the table in [the main note](main.md) remains unchanged. Only the assumed lower bound on $r_*+b$ has changed.

### 6.2. The cost of each support size

Recall that $I(y)$ is the union of all rows of $B$ contained in $y\in U$. It belongs to $B$. The residue of $y$ is $Z=y\setminus I(y)$. In the fibre with core $X$ the residues form the downset

$$
 D_X=\{Z\subseteq W\setminus X:I(X\cup Z)=X\}.
$$

Write $J(y)=\bigcup D(y)$ for the support of the residue downset $D(y)=D_{I(y)}$. Both $D(y)$ and $J(y)$ shrink under inclusion of $y$ in $U$. Each point of $J(y)$ occurs as a singleton in $D(y)$.

**Local notation.** In the supplement $s$ counts the whole two-point region, including the three-member fibres. Keep $V_k,p,q,t$ from Section 2 and set

$$
 z=\mu(V_1),\quad s=\mu\{y\in U:|J(y)|=2\},\quad
 h=\mu\{y\in U:|J(y)|\ge3\}.
$$

Let $h_4$ be the portion of $h$ with $M(y)=4$. The empty support has measure $z$, and singleton supports have total measure $p-z$. Of the two-point supports, measure $t=q-p$ comes from three-member fibres and the rest from squares. Thus $v=p+s+h$ and $\mu(V_4)=p+s+h_4$.

The edge profile in the main note has the extension

$$
 Q(x)=\sum_{j\ge0}2^{-j}\operatorname{dist}(2^jx,\mathbb Z),\qquad L(x)=Q(x)-2x.
$$

The series truncates on dyadic inputs and satisfies the same recursion and symmetry as the finite profile. It converges uniformly, so the bound $L(x)\ge0$ for $0\le x\le1/3$ extends by continuity. To distinguish the aggregate below, write $c(D)$ for the fibre cost $C(D)$ of Section 2. Set

$$
 C=\frac{L(z)}2+\frac{L(p)}6+\frac{L(q)}{12}+\frac{t}{18}.
$$

The identity for $N\delta$ in Section 2 and the expansion
$1/M=\sum_{k\ge1}[M\le k]/(k(k+1))$ give

$$
 \delta\ge \frac1N\sum_{y\in U} c(D(y))+
                 \sum_{k\ge1}\frac{L(\mu(V_k))}{k(k+1)}.
$$

Indeed, apply the edge bound to the upper family $V_k$ for each term. The expansion converges absolutely and the cube is finite. Keeping the first four profile terms and using $c\ge1/10$ on the part of measure $h$, with $c=1/8$ on the part of measure $h_4$, gives the first of the bounds

$$
 \begin{aligned}
 \delta&\ge C+h/10+h_4/40+L(p+s+h_4)/20,\\
 \delta&\ge C+v/4+p/4+z/2+t/12-\beta .
 \end{aligned}
$$

For the second bound, sum $1/M(y)$ as in (B). The empty support contributes $1$ per point in place of the lower estimate $1/2$ on $V_2$, gaining $z/2$. This uses only nonnegativity of $c$ on $V_2$. Substituting $v=1/3-\ell$ and $\epsilon+\beta\le3E/4+5/48=E+d$ in (P2) yields

$$
 C\le E,\qquad C+1/12+p/4+z/2+t/12\le E+d . \tag{P3}
$$

Use $S$ without a subscript for a lower estimate in the supplement. Define

$$
 S_0=1/3-p-10(E-C),\qquad
 S=S_0+\max\left(0,\min\left(\frac{S_0+p}{2},
                            \frac{1/4-p-S_0}{5}\right)\right).
$$

We claim

$$
 s\ge S+8\eta . \tag{P4}
$$

Indeed, from $s=v-p-h$ and the first bound on $\delta$,

$$
 s\ge S_0+10\eta+4\ell+h_4/4+L(p+s+h_4)/2 .
$$

Put $u=p+s+h_4\le1/3$. For $u\le1/6$, $Q(u)=u+Q(2u)/2\ge3u$. Hence the last two terms contribute at least $(p+S_0)/2$. For $1/6\le u\le1/4$, $Q(u)=2u+Q(1-4u)/4\ge1/2$. For $1/4\le u\le1/3$, $Q(u)=u+Q(1-2u)/2\ge1/2$ by $Q(x)\ge x$ up to $2/3$. In both latter cases,

$$
 h_4/4+L(u)/2\ge h_4/4+\max(0,1/4-p-s-h_4)
                   \ge \max(0,1/4-p-s)/4 .
$$

Consequently $5s\ge4S_0+1/4-p+40\eta$ in these cases. Combining the alternatives with the unconditional bound $s\ge S_0+10\eta$ proves (P4).

### 6.3. Testing after adding one point

For $i\in W$, let $p_i$ measure the sets in $U$ with support $\{i\}$, and let $s_i$ measure those with two-point support containing $i$. Then $\sum_i p_i=p-z$ and $\sum_i s_i=2s$. Consider the upper event

$$
 G_i=\{y\subseteq W:\exists x\in R,\ i\in x,\ x\subseteq y\cup\{i\}\}.
$$

Each row of $R$ through $i$ gives two distinct points of this event, with and without $i$. These pairs are disjoint across rows. A core with $i$ in its support omits $i$, and contributes two sets to the singleton group or at most four to the two-point group. Since $r\ge b$, this gives

$$
 \mu(G_i)\ge 2r_i/N=(r-b)/N+2(b-b_i)/N-\eta_i
                 \ge p_i+s_i/2-\eta_i . \tag{P5}
$$

For $y=X\cup Z$ with core $X$, suppose $i\in J(y)$. If $Z\cup\{i\}\in D_X$, then $G_i$ is impossible. Joining its witness to $X$ would produce a row of $B$ through $i$ contained in $y\cup\{i\}$, contradicting $I(y\cup\{i\})=X$. Thus $G_i$ fails on the singleton group for $i$ and on all squares with $i$ free. In a three-member fibre with residues $\varnothing,\{i\},\{j\}$, only $X\cup\{j\}$ can belong to $G_i$, and that set cannot belong to $G_j$. The total exceptional measure for each $i$ is at most $t/3$.

Use three more upper families within $U$. Their descriptions imply the indicated measures.

| Family | Condition on the support | Measure |
| --- | --- | --- |
| $A_i$ | Contained in $\{i\}$ | $z+p_i$ |
| $H_i$ | At most two points, excluding $i$ | $p-p_i+s-s_i$ |
| $K_i$ | At most one point, or two including $i$ | $p+s_i$ |

Intersecting $A_i$ with either $H_i$ or $G_i$ gives a subset of $V_1$. Intersecting $K_i$ with $H_i$ leaves at most a singleton excluding $i$. The same holds with $G_i$ in place of $H_i$, apart from the exceptional measure $t/3$. Thus Harris's inequality, with
$M_i=\max(p-p_i+s-s_i,\ p_i+s_i/2-\eta_i)$, gives

$$
 (p_i+z)M_i\le z,\qquad (p+s_i)M_i\le p-p_i+t/3. \tag{P6}
$$

The first entry of the maximum plus twice the second gives
$3M_i\ge s+p+p_i-2\eta_i\ge S+p+p_i$ by (P4).

### 6.4. A random partition of the coordinates

Let $P=\max_i p_i$. Colour the coordinates independently red or blue with equal probabilities. For each colour take all $y\in U$ with support of size at most two and entirely of that colour. Both families are upper and their intersection is $V_1$, so the product of their measures is at most $z$. Average the product over all colourings.

* Terms with at least one empty support contribute $z^2+z(p-z)+zs/2=zp+zs/2$.
* Two singletons must be distinct, and contribute $((p-z)^2-\sum_i p_i^2)/4$.
* One singleton and one pair must be disjoint. Each ordering of the two colours has probability $1/8$. The total contribution is $((p-z)s-\sum_i p_i s_i)/4$.

Discard the nonnegative terms from two pairs. Using $\sum_i p_i^2\le P(p-z)$ and $\sum_i p_i s_i\le 2sP$ gives

$$
 (2s+p-z)P\ge(p-z)^2+(p+z)s-4z(1-p).
$$

When $S>0$, the quotient is monotone or constant in $s\ge S$, as its numerator and positive denominator are affine in $s$. Use its value at $S$ and its limit at infinity to obtain

$$
 P\ge\min\left(\frac{p+z}2,\
 \frac{(p-z)^2+(p+z)S-4z(1-p)}{2S+p-z}\right). \tag{P7}
$$

For $i$ attaining $P>0$, the first inequality in (P6) yields $s_i\ge s+p-P-z/(P+z)\ge S-z/(P+z)$. Put $x=\max(0,S-z/(P+z))$. The lower estimate on $3M_i$ and both inequalities in (P6) give

$$
 (S+p+P)(P+z)\le3z,\qquad (x+p)(S+p+P)\le3(p-P)+t . \tag{P8}
$$

### 6.5. When one pair carries most of the mass

Group all $y$ of support size two by their exact support. Partition the classes arbitrarily into two parts with measures $c,s-c$. Adjoining $V_2$ to each makes both parts upper. Indeed the support can only stay the same or shrink to size at most one. Their intersection is exactly $V_2$, so Harris gives

$$
 (p+c)(p+s-c)\le p,\qquad c(s-c)\le p(1-p-s).
$$

Suppose $S>0$ and

$$
 2S^2>9p(1-p-S),\qquad A=\frac{S+\sqrt{S^2-4p(1-p-S)}}2. \tag{P9}
$$

Since $s\ge S$, every $c\in[s/3,2s/3]$ would satisfy $c(s-c)\ge2s^2/9>p(1-p-s)$. Thus some single pair $\{i,j\}$ has mass $a>2s/3$. Otherwise every individual class would have mass less than $s/3$. Adding classes one by one, the first partial sum reaching $s/3$ would then be less than $2s/3$, a contradiction. Taking the larger root and applying (P4),

$$
 a\ge\frac{s+\sqrt{s^2-4p(1-p-s)}}2\ge A+4\eta.
$$

The radicand is nondecreasing in $s$ and $s-S\ge8\eta$.

Write $w=z+p_i+p_j\le p$ and let $D$ be the upper family of $y\in U$ whose support is contained in $\{i,j\}$. Its measure is $a+w$. By Section 6.3 the triple intersection $D\cap G_i\cap G_j$ lies in $V_1$, including in the case of a three-member fibre. Applying Harris twice and then (P5) gives

$$
 z\ge(a+w)\mu(G_i)\mu(G_j)\ge(a+w)(a/2-\eta)^2\ge A^3/4 .
$$

Here $a/2-\eta\ge A/2\ge0$.

The two intersections $D\cap G_i$ and $D\cap G_j$ have total measure at most $2z+p_i+p_j+2t/3$. To see this, $D\cap G_i$ allows empty support, singleton support $\{j\}$ and at most one exception per three-member fibre. The other intersection exchanges $i,j$. Apply Harris to each intersection and add (P5) for $i,j$. Since $s_i,s_j\ge a$ and $\eta_i+\eta_j\le\eta$,

$$
 (a+w)(a+w-z-\eta)\le w+z+2t/3 .
$$

Using $a\ge A+4\eta$ we can decrease the left side to $(A+w)(A+w-z)$. Subtracting $w$, this expression decreases for $z\le w\le p$ because $2(A+w)-z-1<0$ by $A+p\le s+p\le1/3$. Taking $w=p$ yields the second of our two tests under (P9),

$$
 A^3\le4z,\qquad (A+p)(A+p-z)\le p+z+2t/3. \tag{P10}
$$

**Lean coverage.** [PairSupport.lean](../lean/PairSupport.lean) proves the partition inequality and the existence of the large pair. [PairEvents.lean](../lean/PairEvents.lean) proves the two-witness count, the exclusion after adding a point and the triple intersection estimate. [PairCubic.lean](../lean/PairCubic.lean) combines these with the missing-column count. The theorem `Trigger.pair_cubic` uses counts, so substitute $NS,NA,N\eta$ in place of $S,A,\eta$. Its column assumption follows from $\eta_i\le\eta$. Its two numerical hypotheses besides the gap and sign conditions are (P4) and $p(1-p-S)\le A(S-A)$ after rescaling. The latter holds with equality in (P9). Dividing its conclusion by $N^3$ gives the first inequality of (P10). The second inequality and the remaining reductions in this supplement are paper calculations.

### 6.6. Covering the parameter space with integer intervals

Run the following command from the repository root.

~~~sh
python -B studies/union-closed-cube-density/scripts/check_pairs.py
~~~

The [program](../scripts/check_pairs.py) covers the full closed cube $(z,p,q)\in[0,1]^3$. At each node it either excludes the entire box by a strict inequality or bisects one closed interval and visits both children. Shared endpoints are included. The split priority multiplies the three widths by $16,2,1$ respectively. The common denominator $D=1800\cdot2^{32}$ represents $d,E,1/3,1/4,1/12$ exactly. All arithmetic uses integers. The script stops with an error if a further split would exceed its depth or precision limit.

1. **Order and cost.** Test $0\le z\le p\le q\le1/3$ and (P3). For the cost, use the lesser endpoint value of $L$ on each dyadic interval of width $2^{-k}$. Indeed the first $k$ summands of $Q$ together with $-2x$ are affine there. The tail is nonnegative and vanishes at both endpoints. For endpoint values $u,v$ and interval width $b$, the midpoint value is exactly $(u+v+b)/2$ because the next summand contributes $b/2$ and all later terms vanish. The unit interval starts with values $0,-2$. Use $\max(0,q_{\min}-p_{\max})$ as a lower estimate for $t$. All divisions in the lower bounds round down, including for negative inputs.
2. **Two-point mass.** Obtain a lower bound on $S_0$ from $p_{\max}$ and the lower bound on $C$. If it is nonpositive, subdivide. Otherwise use
   $S=\max(S_0,\min((3S_0+p)/2,(4S_0+1/4-p)/5))$.
   This expression is nondecreasing in $S_0$. Substitute $p_{\min}$ in the first inner term and $p_{\max}$ in the second. Call the resulting positive lower bound $s_*$. It satisfies $s_*+p_{\max}\le1/3$ since $C$ was bounded below by a value at most $E$ and a positive correction leaves the sum at most $1/4$.
3. **Singleton tests.** Equation (P7) remains valid with $s_*$ because $s\ge s_*$. Bound $(p-z)^2$ below by $\max(0,p_{\min}-z_{\max})^2$. Use the other lower endpoints in the positive term of the numerator and subtract $4z_{\max}(1-p_{\min})$. Only if this lower numerator is positive, divide by the upper denominator $2s_*+p_{\max}-z_{\min}$. Take the minimum with $(p_{\min}+z_{\min})/2$. Only a strictly positive lower bound $P_*$ triggers (P8). Subtract an **upper** estimate $z_{\max}/(P_*+z_{\min})$, rounded up, in computing the lower bound on $x$. Use $q_{\max}-p_{\min}$ for an upper estimate on $t$ in both (P8) and (P10).
4. **Pair tests.** Put $T=p_{\max}(1-s_*-p_{\min})\ge p(1-S-p)$. Only if $2s_*^2>9T$ use (P10). Round the square root down in $(s_*+\sqrt{s_*^2-4T})/2$ to obtain a lower bound on $A$. For the second product in (P10) a nonpositive lower estimate of the second factor cannot produce an exclusion, since the right side has a nonnegative upper estimate.

The computation visits 2,603 nodes. All 1,302 leaves are excluded.

| Reason | Excluded leaves |
| --- | ---: |
| Order or upper limit | 497 |
| (P3) | 212 |
| First inequality of (P8) | 57 |
| Second inequality of (P8) | 65 |
| First inequality of (P10) | 325 |
| Second inequality of (P10) | 146 |

Thus no box can contain the parameters of a scarce family violating (P1). The same search covers every dimension. This conclusion relies on the supplementary paper and integer arguments above.
