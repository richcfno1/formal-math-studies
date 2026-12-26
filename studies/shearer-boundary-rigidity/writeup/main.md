# How close can a second independence root come?

## 1. Which gap?

The signed independence polynomial is the sum of $(-z)^{|J|}$ over all independent sets $J$, including the empty set. Let $G$ be a finite, nonempty, simple, connected graph of order $n$. Its first root $\beta$ is positive, simple and strictly smaller in modulus than every distinct root. For any other root $z\ne\beta$, strict minimality and the reverse triangle inequality give

$$
0<|z|-\beta\le |z-\beta|.
$$

For a positive real competitor the inequalities become an equality between the two gaps. One can therefore seek a sharp lower bound for the distance on the right and try to match it with positive real roots. This leaves a separate question about the left side.

More precisely, minimize $|z-\beta|$ over all such graphs of order $n$ and all distinct competitors, obtaining $d_n$. Write $r_n$ for the restricted minimum with $z$ positive real and $m_n$ for the minimum of $|z|-\beta$. A graph with no competitor contributes no candidate. The three minima can use different graphs.

**Theorem** (`extremal_gaps`). For every integer $n\ge32$ the three minima exist. With $C_n=n(\log n-\log\log n)$,

$$
\begin{aligned}
  0 &< m_n\le d_n\le r_n,\\
  |2\log d_n+C_n| &\le 12n,\\
  |2\log r_n+C_n| &\le 12n,\\
  (C_n-12n)/2 &\le -\log m_n\le C_n+12n.
\end{aligned}
$$

In particular, the negative logarithms of $d_n$ and $r_n$ have the same first two terms, $\tfrac12 n\log n-\tfrac12 n\log\log n$. The error estimate is uniform. At moderate orders the direct finite inequalities below can be more useful. The factor of two between the leading constants for the annular problem remains unresolved.

The input convention follows [Prakash and Sharma, FSTTCS 2025, equation (1)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol360-fsttcs2025/LIPIcs.FSTTCS.2025.48/LIPIcs.FSTTCS.2025.48.pdf#page=1). The fixed-order optimization above is our formulation. Section 8 compares the earlier bounds.

## 2. The boundary and the cost of changing phase

For a vertex set $S$ define

$$
Q_S(p)=\sum_{\substack{J\subseteq S\\J\text{ independent}}}
             \prod_{i\in J}(-p_i).
$$

Write $S+u$ for adjoining $u\notin S$, and $A_u(S)=S\setminus N(u)$ for the vertices of $S$ away from $u$. Partitioning by membership of $u$ gives

$$
Q_{S+u}=Q_S-p_u Q_{A_u(S)}.
$$

Call $S$ interior if all its induced values, including its own, are positive. At a positive boundary vector $p$, all coordinates are strictly positive, $Q_V(p)=0$, and every proper vertex set is interior. The formal predicate `Boundary` is exactly this algebraic condition.

For any positive weights $w$, the minimum of the finitely many $Q_S(bw)$ is continuous in $b$. It is one at zero and nonpositive when a singleton vanishes. At a zero of that minimum every induced value is nonnegative. For a proper nonempty $S$ choose an exterior vertex $u$ with an edge into $S$. Then $Q_S\ge p_u Q_{A_u(S)}>0$ by induction on $|S|$, since the away set is strictly smaller. Hence the zero is on $V$ itself. The empty set has value one, so this proof also handles the singleton graph. The boundary vector satisfies $p_i\le1$ by testing singletons.

For $|z_i|\le p_i$, nested $T\subseteq S$ and interior $S$, the centered estimate is

$$
|Q_T(z)-Q_S(z)|Q_S(p)
  \le \bigl(Q_T(p)-Q_S(p)\bigr)|Q_S(z)|.
\tag{1}
$$

For one deletion $W=S-u$ the difference is $z_u Q_{A_u(W)}(z)$. Induction on $W$ bounds its modulus relative to $|Q_W(z)|$ by the corresponding real decrement divided by $Q_W(p)$. For several deletions, apply the triangle inequality through $W$ and use
$|Q_W(z)|Q_S(p)\le |Q_S(z)|Q_W(p)$, which follows from that one-step bound. The proof in `angular_chain` and `relative_deletion` keeps all denominators cleared. Taking $T=\varnothing$ gives $|Q_S(z)|\ge Q_S(p)$.

Next insert $u$ into an interior $S$. Rewrite the complex value as
$(1-z_u)Q_S(z)-z_u(Q_{A_u(S)}(z)-Q_S(z))$. Applying (1) to the second term and $|1-z_u|\ge1-\Re z_u$ to the first gives

$$
|Q_{S+u}(z)|\ \ge\ Q_{S+u}(p)+(p_u-\Re z_u)Q_S(p).
\tag{2}
$$

If the right side is negative the bound is immediate. Importantly, (2) only needs positivity inside $S$. Later we use it with a slightly enlarged radius where the full real value can be negative.

At the boundary set $S=V-u$. The inequality $|z_u-p_u|^2\le2p_u(p_u-\Re z_u)$ gives

$$
|z_u-p_u|^2 Q_{V-u}(p)\le2p_u|Q_V(z)|.
\tag{3}
$$

In particular the closed polydisc has exactly one zero, $p$. On a positive ray this proves uniqueness at minimum modulus. In `Sharp.lean` a single edge already forces both sharpness claims.

* At $p=(1/2,1/2)$ take $z_\pm=1/2-t^2\pm it\sqrt{1-t^2}$ for $0<t<1$. Both distances from their centres $p_i$ are $t$, both moduli are $1/2$, and the residual is $2t^2$. Every exponent greater than $1/2$ in a bound of distance by a power of the residual fails locally.
* At $p=(x,1-x)$ take $z=(-x,1-x)$ for $0<x<1$. The left side of (3) for the first coordinate divided by $p_1|Q_V(z)|$ is $2x$. Letting $x$ approach one forces the universal constant two.

## 3. Paying for one insertion

Fix the boundary vector and suppress $p$ in $Q$. For a nonempty omitted set $K$, write $S=V\setminus K$. For $0<c\le1$ ask that, whenever $|K|\ge2$, some $i\in K$ satisfies $Q_{S+i}\ge cQ_S$. Checking this apparently exponential collection of conditions reduces to just the pairs

$$
 c Q_{V-\{u,v\}}\le \max(Q_{V-u},Q_{V-v})\qquad(u\ne v).
\tag{4}
$$

The reduction uses the extension ratio $R_v(S)=Q_{S+v}/Q_S$. This ratio decreases under enlargement of $S$ through interior sets avoiding $v$. To see the sign and its quantitative strength simultaneously, consider the determinant

$$
 B(S,u,v)=Q_{S+u}Q_{S+v}-Q_S Q_{S+u+v}.
$$

On an edge $uv$ this equals $p_u p_v Q_{A_u(S)}Q_{A_v(S)}$. Off an edge it is

$$
 p_u Q_{A_u(S)}Q_S\bigl(R_v(A_u(S))-R_v(S)\bigr).
$$

Induction on the larger denominator set proves the ratio claim. At a one-vertex enlargement $S\to S+u$ the difference of ratios is $B(S,u,v)/(Q_S Q_{S+u})$. The displayed identities reduce the sign to smaller sets. The extension numerator itself need not be positive.

Now take any two omitted vertices. The alternative in (4) that holds on $V-\{u,v\}$ still holds for the corresponding insertion on $S$ by ratio monotonicity. Conversely two omissions are a special case. In addition, if $Q_{V-u}$ is maximal among single deletions, every insertion of $v\ne u$ in a subset of $V-u-v$ has ratio at least $c$. This second fact will allow a radial perturbation of **all** induced values in $V-u$.

For a graph-only choice of $c$, suppose $p_i\ge a>0$ and distances are at most $D$. For nonadjacent endpoints and a neighbor $w\in S$ of $u$, the inclusion $A_u(S)\subseteq S-w$, the ratio comparison and $Q_{A_u(S)}\ge Q_{S-w}$ give

$$
B(S,u,v)\ge p_u B(S-w,w,v).
$$

Iterate along a path of length $\ell$ with interior in $S$ until reaching an edge. Deleting vertices can only increase the real value, so
$B(S,u,v)\ge a^{\ell+1}Q_S^2$. If a shortcut edge appears, $a\le1$ makes the shorter estimate sufficient. Choose an omitted vertex and a nearest different omission. A shortest path between them has available interior. Since $Q_{S+u+v}\ge0$, one of the two factors $Q_{S+u},Q_{S+v}$ is at least $a^{(D+1)/2}Q_S$. Thus

$$
c=\sqrt{a^{D+1}}
\tag{5}
$$

works for every omitted set. The square root in this estimate is essential to the distance scale obtained below. The recursive inequality is independent of the expansion over induced bipartite subgraphs in [Bencs, Theorem 1.3](https://arxiv.org/pdf/1409.2527#page=2).

## 4. Reciprocal coordinates and the annulus

Let $M_j(S)=\sum_{K\subseteq S,\ |K|=j}Q_{S-K}$. For $t\ne0$, put $y=1/t-1$. First sum over deleted sets $K$, then over independent sets disjoint from $K$. An independent set $J$ sees a multiplier $(1+y)^{|S|-|J|}$. This proves

$$
 Q_S(tp)=t^{|S|}\sum_{j=0}^{|S|}M_j(S)y^j.
\tag{6}
$$

For $S=V$ the constant term vanishes and $M_1(V)=\sum_i Q_{V-i}>0$. Differentiation at $t=1$ gives $-M_1(V)$, proving simplicity. For $j\ge1$, charge each set of $j+1$ omissions to a legal insertion. Summing over all possible insertions increases the bound, and each smaller omission has $n-j$ preimages counted with the insertion marked. Hence

$$
 c M_{j+1}(V)\le(n-j) M_j(V)\le n M_j(V).
\tag{7}
$$

The analogous estimate for $S\subseteq V-u$, with $u$ maximizing the single deletion, starts at $j=0$ and uses $|S|$ in place of $n$.

For a zero $t\ne1$ of $Q_V(tp)$ one has $|t|>1$. If $2n|y|<c$, the tail of (6) after the linear term has strictly smaller modulus than that term by (7) and a geometric bound. Consequently

$$
 c\le2n|1/t-1|.
\tag{8}
$$

A distance estimate alone still permits another zero almost tangent to the unit circle. To control this, put $r=|t|$ and suppose $4n(r-1)\le c$. At the real point $r$, successive term norms from the first available layer grow by a factor at most $1/4$. The bounds used in Lean are

$$
 Q_V(rp)\ge-2r^n(r-1)M_1(V),\qquad
 Q_S(rp)\ge r^{|S|}Q_S(p)/2\quad(S\subseteq V-u).
$$

The second one gives the full interior hypothesis needed for (2). Insert $u$ with complex weights $tp$ and radii $rp$. Since $M_1(V)\le n Q_{V-u}$, division by a positive factor yields

$$
 (r-\Re t)p_u\le4rn(r-1).
$$

Using $r^2|1/t-1|^2=(r-1)^2+2(r-\Re t)$, one gets $p_u|1/t-1|^2\le9n(r-1)$. Combining with (8) proves

$$
 p_u c^2\le36n^3(r-1).
\tag{9}
$$

When $4n(r-1)>c$ this follows directly from $p_u,c\le1$. Substitution of (5) gives the weighted gap $a^{D+2}/(36n^3)$. For an unweighted graph use the constant boundary vector $p_i=\beta$, set $t=z/\beta$, and apply (8) and (9). The resulting bounds are

$$
 \sqrt{\beta^{D+1}}|z|\le2n|z-\beta|,
 \qquad \beta^{D+3}\le36n^3(|z|-\beta).
\tag{10}
$$

In particular $\beta^{D+3}\le4n^2|z-\beta|^2$. The exponent in the distance estimate comes from the path determinant. The modulus estimate additionally pays for the quadratic phase defect.

## 5. Balancing order against diameter

The elementary inequality $Q_S(p)\ge1-\sum_{i\in S}p_i$ at the boundary gives $\beta\ge1/n$. With $D\le n-1$, (10) alone implies $1\le36n^{n+5}(|z|-\beta)$. To recover a second term in the logarithm, we need a more careful estimate of $\beta$.

Use the actual diameter $D$ and set $s=n-D\ge1$. A closed neighborhood lies within three distance levels from a fixed vertex. Starting at one end of a diameter, all $D+1$ levels are present. Therefore every degree is at most $s+1$.

For degree bound $d$, an induction on $S$ shows that if $0\le h<1$ and all activities are at most $h(1-h)^d$, then

$$
 Q_S\ge (1-h)^{|S-T|} Q_T \quad(T\subseteq S).
$$

Indeed, before inserting $u$ one removes at most $d$ neighbors to reach the away set. The inductive estimate there bounds the insertion cost by $h$ times the current value. With $h=1/(2(d+1))$, Bernoulli's inequality gives $(1-h)^d\ge1/2$. At the first root it follows that $\beta\ge1/(4(d+1))\ge1/(12s)$ when $d=s+1$.

Define the finite maximum

$$
 E_n=\max_{0\le s\le n,\ s\text{ integer}} s^{n-s}.
$$

For each graph, $[12s]^{D+3}\le12^n E_n(12n)^3$. Combining with (10), for every competitor,

$$
 1\le4n^2(12n)^3 12^n E_n |z-\beta|^2,\qquad
 1\le36n^3(12n)^3 12^n E_n (|z|-\beta).
\tag{11}
$$

## 6. An explicit family for both parities

Take a path with $2k+1$ vertices. Replace each endpoint by a clique of size $L+1$, and the centre by a clique of size $1+j$ where $j=0$ or $1$. Keep all other vertices single. Join consecutive fibers completely. The order is $2L+2k+1+j$, and the diameter is $2k$ for $k>0$. An independent set uses at most one vertex per fiber. Summing over the choice in each occupied fiber gives exactly the weighted path polynomial with weight equal to fiber size times the common variable.

Let $L\ge10,\ k\ge3$, and put

$$
 q=\frac1{L+1},\qquad B=q(1-q),\qquad d=(1+j)B,\qquad
 \delta=2\left(\frac{q}{1-q}\right)^{k-1}=\frac{2}{L^{k-1}}.
$$

At argument $Bt$, the endpoint weights are $t(1-q)$, bulk weights are $tB$, and the centre has weight $td$. For an arm starting at an endpoint let

$$
 A_0=1,\quad A_1=1-t(1-q),\quad A_{i+2}=A_{i+1}-tB A_i.
$$

Deleting the centre and factoring the disconnected arms gives
$F(t)=A_k^2-td A_{k-1}^2$. At $t=1$ the exact solution is $A_i=q^i$, so $F(1)<0$.

**Left of one.** On $0\le t\le1$, induction gives $A_{i+1}\ge qA_i>0$. Tracking the deviations from the two characteristic roots of the recurrence at one gives

$$
 A_{i+1}-q A_i\ge(1-q)^{i+1}(1-t),\qquad
 (1-q)A_i-A_{i+1}\le(1-2q)q^i .
$$

At $t\le1-\delta$ the first lower bound for $i=k-1$ dominates the second upper bound. Thus $2A_k\ge A_{k-1}>0$, and $td<1/4$ gives $F(t)>0$ throughout this interval. This excludes any earlier positive root.

**Right of one.** At $t=1+\delta$ we have $td\le1/4$ and $tB\le1/4$. While $A_i>0$ the induction maintains $A_i\le q^i$ and
$A_{i+1}-q A_i\le(1-q)^{i+1}(1-t)$. After the first nonpositive term the alternative invariant is $2A_{i+1}\le A_i\le0$. It propagates by the recurrence and $tB\le1/4$. Either branch gives $2A_k\le-|A_{k-1}|$, so $F(1+\delta)\ge0$. This argument avoids taking a ratio through a zero.

Continuity puts the first positive root in $(B(1-\delta),B)$ and another in $(B,B(1+\delta)]$. Their distance is at most $2B\delta\le4L^{-(k-1)}$. In particular, at $L=10,\ k=20,\ j=1$ the bracket width is $4(10/121)10^{-19}$. The rational example script uses an independent left-to-right transfer over the entire graph.

**Choosing parameters.** Given $n\ge32$, let $s$ maximize $E_n$. Use

$$
 L=\max(10,\lfloor s/2\rfloor-4),\quad k=\lfloor(n-1)/2\rfloor-L,
 \quad j=(n-1)\bmod 2.
$$

This gives $k\ge3$ and the desired order. We have $s\le3L$ and $n-s\le2(k-1)$, except that when $L=10$ the latter bound can require an additive 24. Consequently
$E_n\le3^n L^{2(k-1)}10^{24}$. The pair of positive real roots gives

$$
 E_n r_n^2\le16\cdot3^n\cdot10^{24}.
\tag{12}
$$

The same upper bound applies to the two other minima by inclusion and the reverse triangle inequality.

## 7. Attainment and evaluation of the finite maximum

At a given order there are finitely many possible independent-set families after relabeling to $\{0,\ldots,n-1\}$. The polynomial associated with an actual family is nonzero since its value at zero is one. Its finitely many complex roots belong to a finite union over all families. Differences, distances and differences of moduli consequently range over finite sets. Section 6 supplies nonempty sets for $n\ge32$. This proves attainment even though the Lean definitions quantify over arbitrary finite vertex types.

For $n\ge32$ choose $s=\lceil n/\log n\rceil$. Then $s\le n$ and

$$
 (n-s)\log s\ge C_n-s\log n\ge C_n-2n.
$$

For any positive maximizing integer $s$, write

$$
 (n-s)\log s=C_n+n\log\left(\frac{s\log n}{n}\right)
                  -s\log n+s\log(n/s).
$$

Using $\log x\le x-1$ in both logarithms on the right gives at most $C_n-s$. Thus $C_n-2n\le\log E_n\le C_n$. Taking logarithms in (11) and (12) proves the bounds of Section 1. The explicit error $12n$ absorbs the powers of $n$ and the fixed constants. Finiteness, the estimates with natural logarithms, and the quantifier over every $n\ge32$ are all formalized.

## 8. Relation to earlier results

* [Csikvári, Theorem 1.1 and Section 4](https://csikvarip.web.elte.hu/independence_polynomial_uniqueV2.pdf) gives minimum-modulus uniqueness and discusses weighted versions. [Scott and Sokal, Theorem 2.10 and Section 2.4](https://arxiv.org/pdf/cond-mat/0309352#page=17) connect nonvanishing on polydiscs to positivity, and prove strictness and ratio properties. We use the signed convention throughout, so our positive boundary vector corresponds to negative activities in the usual hard-core convention. The proofs here start from finite subset sums. Equation (1) is consistent with the logarithmic ratio positivity in their Proposition 2.26.
* [Prakash and Sharma, Theorem 2.1 and equation (7)](https://arxiv.org/html/2510.09197v1#S2) provide an injectivity radius $\beta^D/(4n)$ about the first root. Our lower bound on distance is $\beta^{(D+3)/2}/(2n)$. The latter improves the stated radius for $D\ge3$ as a root exclusion estimate. We do not assert injectivity on the larger disk.
* For the annular comparison, their [end of Section 5](https://arxiv.org/pdf/2510.09197#page=18) uses the fixed angle $\theta_G=(\beta/(4n))^D$ from equation (12). Substituting into $r_G(\beta\theta_G)^2/4$ gives the scale $\beta^{3D+2}/(8n(4n)^{2D})$. At $n\ge2$, $D\ge1$, the ratio of the bound in (10) to this scale is $2(4n)^{2D}\beta^{1-2D}/(9n^2)>1$. This is a comparison of the formulas. Our proof does not depend on a bound on the depth of a computation tree. Their results for specific graph families may be stronger.
* Two dense ends connected by a path also occur in [Liu, Tait and Wang on the adjacency spectral gap](https://arxiv.org/abs/2609.37774). That objective concerns eigenvalues of the adjacency matrix. Here the partition function counts independent sets. The explicit graph family suffices to determine two terms in the logarithm without deciding which graphs minimize the gap exactly.

The primary quantitative contribution is the pair of matching distance estimates, together with the explicit weighted bound (9), the annular consequence and the sharp boundary estimate (3). The fixed-order problem is separate from the algorithmic question in Section 7 of Prakash and Sharma. No complexity improvement or exact asymptotic constant for the annular gap is inferred. These are technical notes accompanying open-source Lean code. The literature search recorded in [metadata](../metadata.json) is limited and does not establish priority.
