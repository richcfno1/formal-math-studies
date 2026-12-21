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
