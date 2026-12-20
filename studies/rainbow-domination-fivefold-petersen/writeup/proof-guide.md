# Two-rainbow domination for even steps

The [unnumbered conjecture](https://mdpi-res.com/d_attachment/symmetry/symmetry-13-00809/article_deploy/symmetry-13-00809.pdf#page=10) of Erveš and Žerovnik predicts equality at the upper bounds in their Theorem 1. This gives $4k+3$ when $k\equiv0,4\pmod{10}$. We prove $4k+2$ in both classes.

Represent a column as the two words of colors on $u_{i+rk},v_{i+rk}$ for $0\le r<5$. Advancing $k$ columns moves the first letter of each word to the end. Write $a_i,b_i$ for the two word weights and $w_i=a_i+b_i$. Each empty vertex needs two colors, so
$$10\le a_i+4b_i,\qquad 10\le a_{i-1}+a_{i+1}+w_i+a_i.$$
A column has weight at least three. At three its outer weight is zero. At weights four through six the outer weight is at most $w_i-2$.

Let $p_i=(w_i-4)_+$ and $l_i=(4-w_i)_+$. A weight-three column requires a total of seven outer colors in its two neighbors, so $p_{i-1}+p_{i+1}\ge3l_i$. Suppose the weight is at most $4k+1$. Summation over one period gives $3L\le2P\le2L+2$ for the two sums $P,L$. Any light column forces $P\ge3$, hence $P=3,L=2$ with equality everywhere.

A neighbor of such a column cannot weigh three, since its other neighbor would have to supply seven outer colors at total weight seven. It cannot weigh four, since its other neighbor would have zero excess. Weight five forces its other neighbor to be light, again impossible. Thus both neighbors weigh at least six, contradicting $P=3$.

After shifting the origin the first $k-1$ columns weigh four. The middle inequality on every triple forces all outer weights there to equal two. Equality on the five-cycle gives precisely the columns $Q_j$ obtained from $(12000,00102)$ by cyclically shifting down $2j$ rows and swapping colors when $j$ is odd. Here 3 denotes both colors. The missing outer colors of $Q_0$ force its neighbors to be $Q_{-1},Q_1$ in either order. By symmetry the run is $Q_{t+ie}$ with $e=\pm1$ fixed. The final column must contain both outer words of $Q_{t+(k-1)e},Q_{t+2-e}$. For even $k$ the phases have equal parity. Distinct phases of equal parity require four outer colors, while the last column permits at most three. Thus $ke\equiv2\pmod{10}$.

For the constructions use $t=0$. In classes 0 and 4 take $e=-1,+1$ respectively and close the run with $(02310,10002)$. In class 6 use $e=1$ and $(21210,00201)$. In classes 2 and 8 choose the matching sign and continue the regular run. The three boundary triples are verified in the [technical note](main.md) and [Lean construction](../lean/Answer.lean). The total lower bound $4k$ follows from $3L\le2P$.
