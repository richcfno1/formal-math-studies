# A one-third link bound and a density threshold for Frankl's conjecture

## 1. Statement

Let $\mathcal F\subseteq 2^V$ be closed under binary union and have at least one nonempty member. Put $n=|V|$ and $m=|\mathcal F|$. If every point occurs in fewer than half of the members then

$$
 \boxed{672m+128n\le77\cdot 2^n+160.} \tag{1}
$$

In particular, density at least $11/96$ suffices for Frankl's conclusion. Both assertions are proved in [Main.lean](../lean/Main.lean) as `scarce_density` and `frankl_density`. The statement allows the empty member and unused points. We call a family **scarce** if every point has frequency strictly below one half.

The main structural step uses all the original frequencies to find a point inside **any** nonempty block $K\subseteq V$. For $j\in K$ define the link and its upward closure in $2^{K-j}$ by

$$
 B_j(K)=\{X-j:X\in\mathcal F,\ j\in X\subseteq K\},
 \qquad U_j(K)=\{T\subseteq K-j:\exists Y\in B_j(K),\ Y\subseteq T\}.
$$

Here $K-j$ deletes $j$, and $s+i$ below adjoins $i$.

**Block lemma.** In a scarce union-closed family, every nonempty $K$ admits $j\in K$ with

$$
 3|U_j(K)|<2^{|K|-1}. \tag{2}
$$

A link can be empty. We can apply (2) after any number of deletions, without claiming that the residual family is scarce. We use the edge profile first for (2) and later for the individual layers. We give the separate steps below.

## 2. The edge profile

For any $\mathcal B\subseteq 2^K$ write

$$
 S_K(\mathcal B)=\sum_{x\in\mathcal B}(2|x|-|K|).
$$

This is `mass` in [Cube.lean](../lean/Cube.lean). If $\mathcal B$ is an upper family, pairing opposite endpoints in each direction shows that $S_K(\mathcal B)$ is the number of cube edges with exactly one endpoint in $\mathcal B$.

For integer $0\le x\le 2^d$, use the classical edge profile

$$
 P_0(x)=0,\qquad P_{d+1}(x)=y+P_d(y),\quad y=\min(x,2^{d+1}-x).
$$

For upper $\mathcal B$ on $d$ points,

$$
 S_K(\mathcal B)\ge P_d(|\mathcal B|). \tag{3}
$$

[EdgeIso.lean](../lean/EdgeIso.lean) proves this directly. First prove
$P_d(a+b)+2\min(a,b)\le P_d(a)+P_d(b)$
for nonnegative integers with $a+b\le 2^d$. At $d=0$ at least one summand vanishes. In the step from $d$ to $d+1$ put $N=2^d$ and $a\le b$. For $b\le N$, apply the old inequality to $a,b$ when $a+b\le N$ and to $N-b,N-a$ otherwise, using symmetry. For $b>N$ apply it to $a,b-N$ and drop the nonnegative minimum term. This gives the induction. When $a\le b\le N$, the first two cases also give

$$
 P_{d+1}(a+b)\le P_d(a)+P_d(b)+b-a.
$$

The two slices of an upper family are nested, so their boundary contribution in the splitting direction is exactly $b-a$. Induction proves (3).

For a dyadic fraction $t=x/2^d$ write $Q(t)=P_d(x)/2^d$. The recursion is consistent on finer grids. We need

$$
 Q(t)\ge 2t\quad(0\le t\le1/3),\qquad
 Q(t)\ge t\quad(0\le t\le2/3). \tag{4}
$$

To see these simultaneously, use symmetry and $Q(t)=t+Q(2t)/2$ up to $1/2$. For $t\le1/3$ apply the second bound in dimension $d-1$ to $2t$. For $1/3\le t\le1/2$ use nonnegativity. For $1/2\le t\le2/3$, put $s=1-t$. Then $1-2s\le1/3$ and $Q(t)=s+Q(1-2s)/2\ge 1-s$. The zero-dimensional cases are $0,1$. For $1/6\le t\le1/3$ we also have $Q(t)\ge1/2$ since $Q(2t)\ge 1-2t$ by symmetry and (4). Consequently, for every nonnegative integer $j$,

$$
 Q(t)\ge(j+2)t\quad(2^jt\le1/3),\qquad
 Q(t)\ge jt+2^{-j-1}\quad(1/6\le2^jt\le1/3). \tag{5}
$$

The formal statements in [Profile.lean](../lean/Profile.lean) keep the factor $2^d$ throughout. Only integer cardinalities are substituted into the profile estimates.

## 3. Proof of the block lemma

We use the following single-root criterion in the intersection convention. Let $C$ be a closure operator on $V$ and $D$ its fixed rows. For nonnegative point weights $\ell_i$ set $b(s)=2\sum_{i\in s}\ell_i-\sum_{i\in V}\ell_i$. Define the increasing event $E_j=\{s\subseteq V-j:j\in C(s)\}$. Suppose that

$$
 \sum_{s\in A} b(s)\ge0
 \quad\text{for each }j\text{ and every upper } A\subseteq E_j
 \text{ in }2^{V-j}. \tag{6}
$$

Then $\sum_{x\in H}b(x)\le0$ for every intersection-closed $H$ stable under intersection with $D$. Section 7 below details the proof included in this study.

Use $H=\{V\setminus X:X\in\mathcal F\}$ and $D=H\cup\{V\}$. These are intersection-closed, and $H$ is stable under intersection with $D$. Take the closure given by intersecting all rows of $D$ containing the input. Set $\ell_i=[i\in K]$ for the chosen nonempty block. Scarcity gives

$$
 \sum_{x\in H} b(x)=\sum_{i\in K}(m-2|\{X\in\mathcal F:i\in X\}|)>0.
$$

If $j\notin K$, (6) holds by pairing opposite endpoints in the directions of $K$. For $j\in K$, slice $A$ according to its exact pattern outside $K$. In each slice the inside patterns form an upper family $L$ on $K-j$. For $s\in L$, the relative complement $(K-j)\setminus s$ lies outside $U_j(K)$. Otherwise a row through $j$ inside $K$ would be disjoint from the corresponding member of $A$. Its complement would witness that $j$ was not forced.

Consequently $|L|+|U_j(K)|\le 2^{|K|-1}$. If (2) failed for all $j\in K$, each $L$ would have density at most $2/3$. Equations (3) and (4) give $S_{K-j}(L)\ge |L|$. The contribution to (6) from the slice is $S_{K-j}(L)-|L|$, so (6) holds. This contradicts the positive sum on $H$. See [Force.lean](../lean/Force.lean) and `thin_of_scarce`.

## 4. Five bounds on a layer

Suppose $\mathcal B$ is union-closed on a $d$-point cube, with upward closure of density $u\le1/3$. Write $t=|\mathcal B|/2^d$ and $E=S_K(\mathcal B)/2^d$. We prove

$$
 E\ge\max\left(4t-\frac23,\ \frac{10}3t-\frac12,\
 \frac73t-\frac14,\ \frac43t-\frac18,\ \frac13t-\frac1{16}\right). \tag{7}
$$

Raise the family in one coordinate at a time, moving a row to its upper neighbor exactly when that neighbor is absent. This preserves cardinality. It preserves upward closure in processed directions, since the new lower and upper layers are the intersection and union of the old layers. The final image $\mathcal B^*$ is upper.

At each step union with any original row preserves the current family. For a moving row this follows by taking the upper neighbor after the union. For a stationary row both endpoints after the union are present. Thus an original row can never first become contained in a moving row. If it did, its union with the moving row before that step would already be the intended destination. Write $f(x)$ for the final row obtained from $x$. It follows that the intervals $[x,f(x)]$ are pairwise disjoint, since an intersection would give mutual containment of the two original rows.

With $h_x=|f(x)\setminus x|$, all these intervals lie in the upward closure, so

$$
 \sum_{x\in\mathcal B}2^{h_x}\le 2^d u,\qquad
 S_K(\mathcal B^*)=S_K(\mathcal B)+2\sum_{x\in\mathcal B}h_x.
$$

For integers $h,j\ge0$ we have $2h\le 2j-2+2^{1-j}2^h$, by $1+a\le2^a$ for integer $a=h-j$. By (3),

$$
 E\ge Q(t)-(2j-2)t-2^{1-j}/3. \tag{8}
$$

For $j=0,1,2,3$ and $1/6\le2^jt\le1/3$, substitute both bounds in (5) into (8). This gives
$E\ge\max((4-j)t-2^{1-j}/3,(2-j)t-2^{-j}/6)$.
The two lines meet at $t=2^{-j}/4$. On the two parts of each interval, checking the endpoints proves all five bounds in (7). For $t\le1/48$, use $j=4$ in (8) with $Q(t)\ge6t$ to get $E\ge-1/24$, which suffices. See [Reimer.lean](../lean/Reimer.lean) and [Layers.lean](../lean/Layers.lean).

## 5. Counting the remaining rows

Delete the empty row if present and call the resulting family $G$. Its links are unchanged, and it remains union-closed. For every point the signed column sum on $G$ is at most zero because the original integer sum was strictly negative. In particular the total sum remains nonpositive even if we omit any one column.

Write $G_K=\{x\in G:x\subseteq K\}$. Given nonempty $K$, take $j$ from (2), put $W=K-j$, $R=G_W$ and $B=B_j(K)$. Thus $B$ is union-closed and satisfies (7). Put $r=|R|$, $b=|B|$, $d=|K|$, $N=2^{d-1}$. We have the exact identities

$$
 |G_K|=r+b,\qquad
 S_K(G_K)=S_W(R)+S_W(B)+b-r. \tag{9}
$$

By (2), $3b+1\le N$. Induction using (9), starting at $G_\varnothing=\varnothing$, gives $3|G_K|+1\le2^d$ on every block. In particular $3r+1\le N$. For $d\le2$ the two bounds on $b,r$ give $G_K=\varnothing$. Every member of $G$ has at least three points.

We must have $n\ge7$. Otherwise every row of $G$ contributes nonnegatively to $S_V(G)$, so each must contribute zero. Since $G$ is nonempty, this requires $n=6$ and all its members to be triples. Union closure forces all these triples to coincide, giving a point of positive signed sum on $G$.

For each row of the following table and all $d$ at least the indicated minimum, we claim

$$
 S_K(G_K)\ \ge\ a|G_K|-c\,2^d+(4d+z)/9. \tag{10}
$$

| Minimum $d$ | $a$ | $c$ | $z$ | Lean |
| --- | --- | --- | --- | --- |
| 2 | $16/3$ | $10/9$ | 32 | `tail16` |
| 3 | $13/3$ | $29/36$ | 28 | `tail13` |
| 4 | $10/3$ | $19/36$ | 24 | `tail10` |
| 5 | $7/3$ | $47/144$ | 20 | `tail7` |
| 6 | $4/3$ | $7/36$ | 16 | `tail4` |

For the first line the case $d=2$ is equality. In the induction step insert the same bound on $R$ and $S_W(B)\ge4b-2N/3$ into (9). Relative to the target the difference is at least

$$
 (N/3-r)+(N/3-b)/3-4/9\ \ge\ 0.
$$

For each later line use the previous one on $R$ and the bound of slope $a-1$ from (7) on $B$. The term $b-r$ in (9) makes both slopes equal to $a$. The new $c$ is the average of the previous coefficient and the loss in the chosen line of (7). This proves (10). See [Split.lean](../lean/Split.lean) and [Tail.lean](../lean/Tail.lean).

## 6. The first coordinate

There is a useful gain from the fact that the first point itself has low frequency. For the first link $B$ on $W=V-j$, let $N=2^{n-1}$, $t=b/N$ and $E=S_W(B)/N$ as in Section 4. We claim

$$
 E\ge\tfrac73 t-\tfrac5{24}\qquad\text{or}\qquad E\ge\tfrac1{24}. \tag{11}
$$

For $t\le1/12$ the fourth line of (7) implies the first alternative. For $t\ge1/8$ it implies the second. In the remaining interval, write $s=1-8t\in[0,1/3]$. Three steps of the profile recursion and symmetry give $Q(t)=3t+Q(s)/8$. Take $j=1$ in (8), giving $E\ge Q(t)-1/3$.

* If $s\le1/6$, then $Q(s)\ge3s$ by (5). Hence $Q(t)\ge3/8$ and the second alternative holds.
* If $1/6\le s\le1/3$, then $Q(s)\ge\max(2s,1/2)\ge1/3+2s/3$. Thus $Q(t)\ge7t/3+1/8$, giving the first alternative.

This is `first_layer` in [First.lean](../lean/First.lean).

Now use $K=V$ in (9), omitting the signed contribution of the first point itself. The two inequalities from scarcity on $G$ are

$$
 S_W(R)+S_W(B)\le0,\qquad b\le r.
$$

Since $n-1\ge6$, in the first case of (11) we may use the fourth row of (10) to obtain

$$
 0\ge \tfrac73(r+b)-\left(\tfrac{47}{144}+\tfrac5{24}\right)N+
       (4n+16)/9.
$$

With $m\le r+b+1$ this gives $m\le(11/96)2^n-(4n-5)/21$. In the second case use the last row of (10) to obtain

$$
 0\ge\tfrac43 r-\left(\tfrac7{36}-\tfrac1{24}\right)N+
       (4n+12)/9.
$$

Here $m\le 2r+1$, giving $m\le(11/96)2^n-2n/3-1$. This is stronger than the first case. Clearing denominators gives (1), and $n\ge7$ gives the density conclusion including equality. No small cases or finite optimization problems are left to a search program.

## 7. The single-root step used in Section 3

The modules through [Weights.lean](../lean/Weights.lean) give a self-contained version of the argument from [PR 145](https://github.com/richcfno1/formal-math-studies/pull/145). Here is the sufficiency direction in the notation of Section 3.

For any nonnegative decreasing function $w$ on $2^V$, the upper tests (6) imply

$$
 \ell_j\sum_{t\in E_j}w(t)
 \le\sum_{t\in E_j}w(t)\sum_{i\in t,\ t-i\notin E_j}\ell_i. \tag{11}
$$

On $2^{V-j}$ start with $f=w1_{E_j}$. In each direction average each decreasing pair of values, leaving ordered pairs unchanged. This preserves mass and support in the increasing event, as well as monotonicity in earlier directions. In the chosen direction the sum of the positive upward differences is unchanged. In any other direction it cannot increase. Indeed the operation $P$ on pairs is monotone and preserves sums. For two pairs $u,v$, subtract $P(v)$ from $P(u\vee v)$ to bound $(P(u)-P(v))_+$ componentwise. The sum of the resulting bound equals the sum of $(u-v)_+$.

After all directions, the resulting increasing function $g$ satisfies $\sum g(t)b(t)\ge0$ by (6) on its positive superlevel sets. Its total positive upward difference weighted by the directions is $\sum g(t)b(t)+\ell_j\sum g(t)$. For the original $f$ that difference was the right side of (11). This proves (11).

For any nonnegative decreasing $a$, give each $s$ mass $w(s)=a(C(s))/m(C(s))$, where $m(x)$ counts sets generating the closed row $x$. For closed $y\subseteq x$, adjoining $x\setminus y$ injects generators of $y$ into generators of $x$. Thus $w$ is decreasing. On an edge $s,s+i$ with $i\notin s$, put $y=C(s)$, $x=C(s+i)$, $T=x\setminus(y+i)$ and $k=|T|$. Then

$$
 (2k+1)w(s+i)+[i\notin y,\ y+i\in D]w(s)
 \le w(s)+[x-i\in D]w(s+i).
$$

When $i\in y$ or $y+i$ is closed the claim follows directly. Otherwise each generator of $y$ gives $2^k$ distinct generators of $x$ by adjoining $i$ and any subset of $T$. If $x-i$ is nonclosed then adjoining just $T$ gives one more. All are distinct by intersection with $y$ and its complement. Use $2^k\ge2k$ and $a(y)\ge a(x)$.

Summing in direction $i$, the extra right term counts $a(x)$ for closed rows containing $i$ with $x-i$ closed, since every generator of each such row contains $i$. The extra left term counts $a(x-i)$ for precisely these rows and is at least as large. Thus

$$
 2\sum_{s:i\notin s}k\,w(s+i)
 \le\sum_{s:i\notin s}(w(s)-w(s+i)).
$$

In the sum of (11) over $j$, the term $\ell_i w(s+i)$ occurs exactly $k$ times. The last estimate and pairing endpoints now give

$$
 \sum_{x\in D}a(x)b(x)
 =\sum_s w(s)b(s)+2\sum_j\ell_j\sum_{s\in E_j}w(s)\le0.
$$

For stable $H$, adjoin $H$ to $D$. This preserves intersection closure and only shrinks the forcing events, so (6) persists. The downset generated by $H$ selects exactly $H$ within $D\cup H$ by stability. Taking its indicator as $a$ proves the needed conclusion.

## 8. Prior work and limits

[Long, Theorem 1](https://hexagonmath.org/pdf/2612.01185v1#page=1) gives the density $17/48$ and [pages 4–5](https://hexagonmath.org/pdf/2612.01185v1#page=5) use bounds at thirds for the edge profile. The classical edge-isoperimetric result is also stated in [Ellis, Keller and Lifshitz, Theorem 1.1](https://arxiv.org/pdf/1702.01675#page=2). For Reimer's raising method see [Bruhn and Schaudt, Lemmas 27 and 29](https://arxiv.org/pdf/1309.3297#page=23).

The deletion order and the idea of omitting the first column build on parallel project notes `Frankl/structure/Peel.md` and `PeelTwo.md`, which used a one-half link condition. Related notes `PeelQuarter.md` and `PeelSecond.md` reached a quarter and 9/40 with further estimates. Independent parallel notes `Frankl-Bridge/structure/LocalThird.md` also use the single-root criterion on small blocks. The earlier [uniform closure study](https://github.com/richcfno1/formal-math-studies/pull/144) supplied the starting condition. Here the single-root tests permit the one-third bound. The proof uses no results from those notes as assumptions.

This study settles a restricted density range. A family below the stated threshold may still have a point in half its members. Neither a general proof nor a counterexample follows from (1).
