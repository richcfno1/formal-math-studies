# A one-third link bound and a density threshold for Frankl's conjecture

## 1. Statement

Let $\mathcal F\subseteq 2^V$ be closed under binary union and have at least one nonempty member. Put $n=|V|$ and $m=|\mathcal F|$. If every point occurs in fewer than half of the members then

$$
 \boxed{120m+40n<12\cdot 2^n+145.} \tag{1}
$$

In particular, density at least $1/10$ suffices for Frankl's conclusion. Both assertions are proved in [Main.lean](../lean/Main.lean) as `scarce_tenth` and `frankl_tenth`. Sections 2–6 give a first bound of $5/48$. The [proof of the sharper bound](proof-guide.md) tracks the shape of the fibres and uses two upper-family intersection estimates. The statement allows the empty member and unused points. We call a family **scarce** if every point has frequency strictly below one half.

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

To see these simultaneously, use symmetry and $Q(t)=t+Q(2t)/2$ up to $1/2$. For $t\le1/3$ apply the second bound in dimension $d-1$ to $2t$. For $1/3\le t\le1/2$ use nonnegativity. For $1/2\le t\le2/3$, put $s=1-t$. Then $1-2s\le1/3$ and $Q(t)=s+Q(1-2s)/2\ge 1-s$. The zero-dimensional cases are $0,1$.

The formal statements in [Profile.lean](../lean/Profile.lean) keep the factor $2^d$ throughout. Only integer cardinalities are substituted into the profile estimates.

## 3. Proof of the block lemma

We use the following single-root criterion in the intersection convention. Let $C$ be a closure operator on $V$ and $D$ its fixed rows. For nonnegative point weights $\ell_i$ set $b(s)=2\sum_{i\in s}\ell_i-\sum_{i\in V}\ell_i$. Define the increasing event $E_j=\{s\subseteq V-j:j\in C(s)\}$. Suppose that

$$
 \sum_{s\in A} b(s)\ge0
 \quad\text{for each }j\text{ and every upper } A\subseteq E_j
 \text{ in }2^{V-j}. \tag{5}
$$

Then $\sum_{x\in H}b(x)\le0$ for every intersection-closed $H$ stable under intersection with $D$. Section 7 below details the proof included in this study.

Use $H=\{V\setminus X:X\in\mathcal F\}$ and $D=H\cup\{V\}$. These are intersection-closed, and $H$ is stable under intersection with $D$. Take the closure given by intersecting all rows of $D$ containing the input. Set $\ell_i=[i\in K]$ for the chosen nonempty block. Scarcity gives

$$
 \sum_{x\in H} b(x)=\sum_{i\in K}(m-2|\{X\in\mathcal F:i\in X\}|)>0.
$$

If $j\notin K$, (5) holds by pairing opposite endpoints in the directions of $K$. For $j\in K$, slice $A$ according to its exact pattern outside $K$. In each slice the inside patterns form an upper family $L$ on $K-j$. For $s\in L$, the relative complement $(K-j)\setminus s$ lies outside $U_j(K)$. Otherwise a row through $j$ inside $K$ would be disjoint from the corresponding member of $A$. Its complement would witness that $j$ was not forced.

Consequently $|L|+|U_j(K)|\le 2^{|K|-1}$. If (2) failed for all $j\in K$, each $L$ would have density at most $2/3$. Equations (3) and (4) give $S_{K-j}(L)\ge |L|$. The contribution to (5) from the slice is $S_{K-j}(L)-|L|$, so (5) holds. This contradicts the positive sum on $H$. See [Force.lean](../lean/Force.lean) and `thin_of_scarce`.

## 4. Distributing each row over its generators

Let $B$ be a union-closed family in $2^W$, let $U$ be its upward closure, and put $b=|B|$, $u=|U|$. We use **counts** throughout. If $3u<2^{|W|}$, we claim

$$
 S_W(B)\ge\max\left(3b-u,\ 2b-u/2,\ b-u/4\right). \tag{6}
$$

For $y\in U$, let $I(y)$ be the union of all rows in $B$ contained in $y$. At least one such row exists, so union closure gives $I(y)\in B$. It is the unique largest row inside $y$. For $x\in B$ define

$$
 D_x=\{z\subseteq W:z\cap x=\varnothing,\ I(x\cup z)=x\},\qquad m_x=|D_x|.
$$

Each $D_x$ is a downset containing the empty set. If $x\subseteq x'$ are rows, then $D_{x'}\subseteq D_x$. Indeed, for $z\in D_{x'}$, every row inside $x\cup z$ lies in $x'$ and therefore in $(x\cup z)\cap x'=x$. The fibres $x\cup z$ for $z\in D_x$ partition $U$, so $\sum_{x\in B}m_x=u$. See [Basin.lean](../lean/Basin.lean).

Give each $y\in U$ weight $w(y)=1/m_{I(y)}$, setting the weight to zero outside $U$. Each fibre receives total weight one. Since $I$ is increasing and the downsets shrink with inclusion of their indices, $w$ is increasing as well. Its positive superlevel sets are upper families of density below one third. Apply (3) and (4) to these sets and sum over the successive increments of the weight. This gives

$$
 2b\le\sum_{y\in U} w(y)(2|y|-|W|)
     =S_W(B)+\sum_{x\in B}\frac{2}{m_x}\sum_{z\in D_x}|z|. \tag{7}
$$

The formal proof in [UpMass.lean](../lean/UpMass.lean) and [Transfer.lean](../lean/Transfer.lean) subtracts two inside the weighted sum. If $B$ is empty all sums vanish. All divisions used for fibres have strictly positive denominators.

For a downset of size $m$, the sum of the row sizes equals its number $e$ of internal edges. We use

$$
 2e\le m(m-1),\qquad 4e\le m^2,\qquad 8e\le 4m+m^2. \tag{8}
$$

The first two hold for simple graphs and simple bipartite graphs respectively. For the third, split into two sections of sizes $a\ge c$. The sections are downsets and the smaller lies in the larger, with exactly $c$ edges crossing. If $a\ge4$, induct on both sections and use $8c\le2ac$. If $a\le4$, apply the second bound to both sections and use $(a-c)^2\le4(a-c)$. In dimension zero the edge count is zero. [DownEdges.lean](../lean/DownEdges.lean) proves all three simultaneously by induction.

Thus each term $2e_x/m_x$ in (7) is bounded above by each of $m_x-1$, $m_x/2$ and $1+m_x/4$. Summing proves (6).

## 5. Counting the remaining rows

Delete the empty row if present and call the resulting family $G$. Its links are unchanged, and it remains union-closed. For every point the signed column sum on $G$ is at most zero because the original integer sum was strictly negative. In particular the total sum remains nonpositive even if we omit any one column.

Write $G_K=\{x\in G:x\subseteq K\}$. Given nonempty $K$, take $j$ from (2), put $W=K-j$, $R=G_W$ and $B=B_j(K)$. Thus $B$ is union-closed and satisfies (6). Put $r=|R|$, $b=|B|$, $d=|K|$, $N=2^{d-1}$. We have the exact identities

$$
 |G_K|=r+b,\qquad
 S_K(G_K)=S_W(R)+S_W(B)+b-r. \tag{9}
$$

By (2), $3b+1\le N$. Induction using (9), starting at $G_\varnothing=\varnothing$, gives $3|G_K|+1\le2^d$ on every block. In particular $3r+1\le N$. For $d\le2$ the two bounds on $b,r$ give $G_K=\varnothing$. Every member of $G$ has at least three points.

We must have $n\ge7$. Otherwise every row of $G$ contributes nonnegatively to $S_V(G)$, so each must contribute zero. Since $G$ is nonempty, this requires $n=6$ and all its members to be triples. Union closure forces all these triples to coincide, giving a point of positive signed sum on $G$.

The following estimates hold for each block of size $d$ in the stated range. Let $h=|G_K|$.

| Minimum $d$ | Lower bound for $S_K(G_K)$ | Lean |
| --- | --- | --- |
| 2 | $4h-\tfrac23 2^d+(2d+4)/3$ | `tail_four` |
| 3 | $3h-\tfrac5{12}2^d+(4d+5)/6$ | `tail_three` |
| 4 | $2h-\tfrac14 2^d+(8d+3)/12$ | `tail_two` |

To prove the first line, the base case $d=2$ is equality. Apply the same line on $R$ by induction and use $S_W(B)\ge 3b-u$ from (6), where $u=|U_j(K)|$. In (9) the excess above the desired bound is at least

$$
 (N/3-r)+(N/3-u)-2/3\ \ge\ 0,
$$

using $3r+1\le N$ and $3u+1\le N$. For the second line use the first on $R$ and $S_W(B)\ge 2b-u/2$. For the last line use the second on $R$ and $S_W(B)\ge b-u/4$. In both calculations substitute $u\le(N-1)/3$. The term $b-r$ in (9) equalizes the coefficients of the two row counts. See [Split.lean](../lean/Split.lean) and [Tail.lean](../lean/Tail.lean).

## 6. Omitting one column

Apply (9) to $K=V$. We may omit the first column from the total since each remaining column has nonpositive signed sum. Using $n-1\ge4$, the last line of the table on $R$ and the middle bound of (6) on $B$ gives

$$
 \begin{aligned}
 0&\ge S_W(R)+S_W(B)\\
  &\ge 2r-\frac14 N+\frac{8n-5}{12}+2b-\frac{N-1}{6}\\
  &= 2(r+b)-\frac5{12}\,2^{n-1}+\frac{8n-3}{12}.
 \end{aligned} \tag{10}
$$

Since $r+b\ge m-1$, multiplying by 24 gives $48m+16n\le5\cdot2^n+54$. Now $16n>54$, so $48m<5\cdot2^n$. This is the intermediate threshold in [Threshold.lean](../lean/Threshold.lean). For (1), see the [continuation of the proof](proof-guide.md). Both arguments avoid enumeration.

## 7. The single-root step used in Section 3

The modules through [Weights.lean](../lean/Weights.lean) give a self-contained version of the argument from [PR 145](https://github.com/richcfno1/formal-math-studies/pull/145). Here is the sufficiency direction in the notation of Section 3.

For any nonnegative decreasing function $w$ on $2^V$, the upper tests (5) imply

$$
 \ell_j\sum_{t\in E_j}w(t)
 \le\sum_{t\in E_j}w(t)\sum_{i\in t,\ t-i\notin E_j}\ell_i. \tag{11}
$$

On $2^{V-j}$ start with $f=w1_{E_j}$. In each direction average each decreasing pair of values, leaving ordered pairs unchanged. This preserves mass and support in the increasing event, as well as monotonicity in earlier directions. In the chosen direction the sum of the positive upward differences is unchanged. In any other direction it cannot increase. Indeed the operation $P$ on pairs is monotone and preserves sums. For two pairs $u,v$, subtract $P(v)$ from $P(u\vee v)$ to bound $(P(u)-P(v))_+$ componentwise. The sum of the resulting bound equals the sum of $(u-v)_+$.

After all directions, the resulting increasing function $g$ satisfies $\sum g(t)b(t)\ge0$ by (5) on its positive superlevel sets. Its total positive upward difference weighted by the directions is $\sum g(t)b(t)+\ell_j\sum g(t)$. For the original $f$ that difference was the right side of (11). This proves (11).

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

For stable $H$, adjoin $H$ to $D$. This preserves intersection closure and only shrinks the forcing events, so (5) persists. The downset generated by $H$ selects exactly $H$ within $D\cup H$ by stability. Taking its indicator as $a$ proves the needed conclusion.

## 8. Prior work and limits

[Long, Theorem 1](https://hexagonmath.org/pdf/2612.01185v1#page=1) gives the density $17/48$ and [pages 4–5](https://hexagonmath.org/pdf/2612.01185v1#page=5) use bounds at thirds for the edge profile. The classical edge-isoperimetric result is also stated in [Ellis, Keller and Lifshitz, Theorem 1.1](https://arxiv.org/pdf/1702.01675#page=2). The [initial version of this study](https://github.com/richcfno1/formal-math-studies/tree/d7e18b16371efb8c05a1bd9193f845da783b27cf/studies/union-closed-cube-density) used [Reimer's raising method](https://arxiv.org/pdf/1309.3297#page=23) to obtain $11/96$. Distributing mass to generators gives (6) directly and improves that threshold.

The deletion order and the idea of omitting the first column build on parallel project notes `Frankl/structure/Peel.md` and `PeelTwo.md`, which used a one-half link condition. Related notes `PeelQuarter.md` and `PeelSecond.md` reached a quarter and 9/40 with further estimates. Independent parallel notes `Frankl-Bridge/structure/LocalThird.md` also use the single-root criterion on small blocks. The earlier [uniform closure study](https://github.com/richcfno1/formal-math-studies/pull/144) supplied the starting condition. Here the single-root tests permit the one-third bound. The proof uses no results from those notes as assumptions.

This study settles a restricted density range. A family below the stated threshold may still have a point in half its members. Neither a general proof nor a counterexample follows from (1).

## 9. Supplementary estimates

The [supplement](proof-guide.md#6-supplementary-pair-calculation) follows the parallel project notes `PeelPairs.md` and `PeelPairs.py` and includes all the mathematical details and code needed to reproduce the parameter search at $39/400$. Its extra idea is to group fibres by the exact pair of coordinates on which the residue can vary. This allows a three-member fibre and a square to contribute together. Three supplementary Lean modules prove the pair concentration lemma, a bound on a triple intersection and the resulting conditional cubic inequality. The other steps of the supplement, including the integer interval calculation, are outside the formal proof. The study's density theorem in Lean remains the result at $1/10$.
