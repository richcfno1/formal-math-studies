# The second Zagreb connection index near a perfect matching

*Technical note accompanying the Lean formalization.*

**Result.** Among trees of order $2m+r$ admitting a matching of size $m$, where $m\geq4$ and $r=1,2$, we determine the largest second Zagreb connection index and its unique maximizer. The extremal tree has $m-1$ two-edge arms and $r+1$ direct leaves. This proves both special-order assertions of Wang, Zhong and Ding, Conjecture 3.1(1)–(2). Their general assertion has a published online counterexample. We obtain a separate result for the two specified orders by bounding three-step walks and retaining a correction to a degree-moment estimate.

## 1. The two sharp bounds

Let $T$ be a finite simple tree. Set $\tau(x)=|\{z:d_T(x,z)=2\}|$, where $d_T$ is graph distance. A matching consists of pairwise vertex-disjoint edges. Write $\nu(T)$ for its maximum size and put

$$ Z(T)=ZC_2(T)=\sum_{xy\in E(T)}\tau(x)\tau(y). $$

**Theorem 1.** Suppose $m\geq4$, $r\in\{1,2\}$, $|V(T)|=2m+r$ and $\nu(T)\geq m$. Then

$$ Z(T)\leq (m-1)(m+r-1)(m+r+1)=:M_r. $$

Equality holds exactly when $T$ is isomorphic to the tree $S_{m,r}$ obtained by subdividing $m-1$ distinct edges of a star of degree $m+r$, once each. Equivalently $T$ has a vertex of degree $m+r$. This tree has matching number exactly $m$.

## 2. The scope of the conjecture

At $r=1$ the bound is $m(m-1)(m+2)$. At $r=2$ it is $(m-1)(m+1)(m+3)$. With $\nu(T)=m$ these are precisely the two numbered assertions on p. 128 of [1]. Figure 10 on p. 129 shows $S_{m,1}$ and $S_{m,2}$ respectively. The first has two direct leaves and the second has three. The authors discuss $(n,m)=(10,4)$ and $(12,5)$ immediately before the conjecture. Theorem 1 treats all $m$ and allows a perfect matching as well when $r=2$.

The preceding general assertion in [1] predicts that one of three templates suffices for every order and matching number in the stated range. LuminaBench [2] disproved this with a tree of order 17 and matching number 6. Its index is 612, compared with 600, 608 and 608 for those three templates. The difference $17-2\cdot6=5$ places that example outside both numbered assertions. We make no claim to the general disproof.

The same invariant is also called the second leap Zagreb index $LM_2$. In [3, Theorem 2] the order is fixed and diameter at least three is required. A balanced double star has matching number two and cannot be extremal here. Other relevant results concern the modified first index under a matching constraint [4] or a domination constraint [5]. A search through 19 December 2026 by title, authors, both names of the invariant, matching and near-perfect matching, including public proof repositories, found no earlier resolution of the two numbered assertions. This is a bibliographic observation, without a priority guarantee.

## 3. Three-step walks

Choose a bipartition $A,B$ with $a=|A|\leq b=|B|$. Put $s=b-1$, $t=a-1$, and $e(x)=\deg(x)-1$. Every vertex has positive degree. Counting edges from each side gives

$$ \sum_{x\in A} e(x)=s,\qquad \sum_{w\in B} e(w)=t. \qquad (1) $$

In a tree, two distinct vertices have at most one common neighbour. If they have one, their distance is two. Consequently

$$ \tau(y)=\sum_{x\sim y} e(x). $$

Let $W(x,w)$ count walks $x,y,z,w$ with three successive edges. Expanding both factors on each middle edge and then summing by the endpoints gives

$$ Z(T)=\sum_{x\in A}\sum_{w\in B} e(x)e(w)W(x,w). \qquad (2) $$

Indeed orient the middle edge from $y\in B$ to $z\in A$. Each such edge is used once. Its two factors are sums over choices of $x$ and $w$ respectively.

For nonadjacent $x,w$ the walk must be a path, since a reversal would imply $x\sim w$. Thus $W(x,w)\leq1$. For adjacent endpoints, either $y=w$ or $z=x$, since a simple three-edge path would give a cycle. The two choices intersect in exactly one walk. Hence in this case $W(x,w)=1+e(x)+e(w)$. Inserting the resulting upper bound in (2) yields

$$ Z(T)\leq st+t\sum_{x\in A}e(x)^2+s\sum_{w\in B}e(w)^2. \qquad (3) $$

## 4. How matching affects the moments

Let $p+1$ and $q+1$ count the nonleaves on sides $A$ and $B$. Each side contains at least $m$ vertices, one for every matching edge. By (1) both counts are positive. There is no edge between leaves in a connected tree with more than two vertices. Each matching edge therefore uses a different nonleaf, so

$$ p+q\geq m-2. \qquad (4) $$

Define $u=s-p-1$ and $v=t-q-1$. These are nonnegative since each positive excess is at least one. For the first side the positive excesses have the form $1+d_i$ with $d_i\geq0$ and $\sum_i d_i=u$. Their squares satisfy

$$ \sum_{x\in A}e(x)^2=s+\sum_i d_i(1+d_i)\leq s+u(1+u). $$

Since $s=p+1+u$, the right side equals $s(1+u)-up$. The second side gives $t(1+v)-vq$. Substituting into (3) gives the key estimate

$$ Z(T)+tup+svq\leq st(3+u+v). \qquad (5) $$

This estimate applies to every tree with a matching of size at least two. By (1) and (4),

$$ 3+u+v = a+b-1-p-q\leq m+r+1. \qquad (6) $$

For $r=2$ and $a=b$, dropping both extra terms on the left of (5) would allow $m^2(m+3)$, which is $m+3$ above the proposed maximum. We show next that the gap closes strictly.

## 5. Eliminating the balanced alternative

As $m\leq a\leq b$ and $a+b=2m+r$, either $a=m$ or $r=2$ and $a=b=m+1$.

**Case 1.** Suppose $a=b=m+1$, so $s=t=m$. If $p+q>m-2$, inequality (6) is strict. Then

$$ Z(T)\leq m^2(m+2)<m^2(m+3)-(m+3)=M_2, $$

since $m^2>m+3$. Otherwise $p+q=m-2$. We have $u=q+1$ and $v=p+1$, so the correction in (5) satisfies

$$ m(up+vq)\geq m(p+q)=m(m-2)>m+3. $$

The last inequality holds already at $m=4$ and its margin increases thereafter. Again (5) gives $Z(T)<M_2$. In particular this rules out all trees with a perfect matching at this order.

**Case 2.** Suppose $a=m$, $b=m+r$. Then $s=m+r-1$, $t=m-1$ and (5)–(6) give $Z(T)\leq M_r$. Equality requires $p+q=m-2$ and $tup+svq=0$. Now $u=q+r$ is positive. It follows that $p=0$, so $A$ has exactly one nonleaf $c$. By (1) its excess is $s$ and its degree is $m+r$.

This proves the bound and necessity of the degree condition. To finish, we determine every tree satisfying that condition and check that the maximum is attained.

## 6. The arms and the equality case

Suppose a vertex $c$ has degree $m+r$. Name its side $A$. The opposite side contains its $m+r$ neighbours, and $A$ has at least $m$ vertices. The known order forces $|A|=m$ and $B=N(c)$. By (1) the other $m-1$ vertices in $A$ have excess zero. Hence they are leaves.

The nonleaves cover the matching edges, so at least $m-1$ members of $B$ are nonleaves. Their excesses sum to $m-1$, forcing exactly $m-1$ such vertices, all of degree two. Each is adjacent to $c$ and one leaf in $A$. Conversely each leaf in $A$ has a unique neighbour in $B$. Thus these incidences pair the two sets bijectively. The remaining $r+1$ vertices of $B$ are direct leaves of $c$. This gives an isomorphism to $S_{m,r}$ by numbering the pairs and the direct leaves separately.

The construction works for every $r\geq0$. The $m-1$ outer edges together with one edge from $c$ to a direct leaf are a matching of size $m$, and the side containing $c$ certifies maximality. For the index, only $x=c$ and the $m-1$ two-valent choices of $w$ contribute in (2). These pairs are adjacent, so

$$ Z(S_{m,r})=(m-1)(m+r-1)(m+r+1). $$

This proves Theorem 1. The score calculation for arbitrary $r$ describes this single family. The extremal comparison in the theorem covers exactly $r=1,2$.

## 7. Formalization and independent tests

Lean verifies `Zagreb.first` and `Zagreb.second` with Mathlib’s `SimpleGraph.IsTree` and an explicit maximum matching predicate. The connection count uses distinct nonadjacent endpoints with a common neighbour. `classification` assumes only the existence of the matching. `rigid` constructs the graph isomorphism and `all_orders` supplies the extremal examples.

An independent enumeration roots each unlabelled tree at a centroid and identifies the two rootings when a central edge splits it in half. Breadth-first search gives distances. A leaf edge can be included in a maximum matching by exchanging the edge at its neighbour, so successive leaf-edge deletions determine the matching number. Each order has one maximizing isomorphism type. Entries pair consecutive orders with the same $m=4,5,6,7$ respectively.

| $n$ | Trees with $\nu\geq m$ | Maximum |
|---|---|---|
| $9\,/\,10$ | $20\,/\,67$ | $72\,/\,105$ |
| $11\,/\,12$ | $76\,/\,291$ | $140\,/\,192$ |
| $13\,/\,14$ | $313\,/\,1354$ | $240\,/\,315$ |
| $15\,/\,16$ | $1361\,/\,6587$ | $378\,/\,480$ |

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### References

[1] X. Wang, L. Zhong and G. Ding, [On maximum Zagreb connection indices for trees with fixed matching number](https://combinatorialpress.com/article/ars/volume%20164/on-maximum-zagreb-connection-indices-for-trees-with-fixed-matching-number.pdf#page=12), Ars Combinatoria 164 (2025), 117–131. DOI 10.61091/ars164-07.

[2] LuminaBench, [A tree exceeding the proposed second Zagreb connection maximum](https://github.com/LuminaBench/solved-conjectures/tree/main/solves/zagreb-tree), 2 December 2026.

[3] Z. Shao et al., [Leap Zagreb indices of trees and unicyclic graphs](https://scidar.kg.ac.rs/handle/123456789/16303), Communications in Combinatorics and Optimization 3 (2018), 179–194.

[4] [The modified first Zagreb connection index and the trees with given order and size of matchings](https://doi.org/10.5937/spsunp2102085n), Scientific Publications of the State University of Novi Pazar, Series A 13 (2021), 85–94.

[5] Z. Raza and S. Akhter, [On maximum Zagreb connection indices for trees with fixed domination number](https://doi.org/10.1016/j.chaos.2023.113242), Chaos, Solitons & Fractals 169 (2023), 113242.
