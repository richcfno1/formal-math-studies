# How many promised rebates can fail?

## The question

Write the bids in descending order, indexed from zero and padded with zeros. The uniform price is $v_m$ and total VCG revenue is $m v_m$. Measure rebates in units of $m$ throughout, so the available budget is $v_m$. The economic interpretation needs $1\le m<n$. The algebra also works at $m=0$ with a unit scaling convention.

A bidder at rank $i$ receives a promise $F(v_{-i})$, where $v_{-i}$ denotes deletion of that rank. The function need have no regularity. Demand nonnegative promises at every profile. For every set $S$ of $s$ indices from $\{0,\ldots,n-1\}$ require

$$
\sum_{i<n}F(v_{-i})\le v_m,\qquad
\sum_{i\in S}F(v_{-i})\ge T v_m.
$$

The budget includes even undelivered promises. No recovery or reallocation is allowed. Any superset of $S$ also achieves the bound by nonnegativity. The inequalities include the zero-price case without taking a ratio.

The threshold utility calculation in `Main` takes the critical price and the tie priority as given. For a fixed rebate, winning gains the true value minus the price, so reporting truthfully weakly dominates any other report. A nonnegative rebate gives individual rationality. This applies to promised utilities and to fixed delivery indicators independent of the recipient's report. Allowing an adversary to cancel the rebate based on that report could change the incentives. The formalization starts from the ranked price and rebate model and does not derive it from a general characterization of truthful allocation mechanisms.

The classical benchmark $s=n$ is studied by [Guo and Conitzer, Theorems 1 and 2](https://www.cs.cmu.edu/~conitzer/redistributionGEB08.pdf#page=18) and [Moulin](https://ideas.repec.org/a/eee/jetheo/v144y2009i1p96-119.html). Binary tests and linear extension follow the approach for ordinary redistribution. With losses, the cheapest set of $s$ recipients may change with the profile and the rule. A crucial issue is whether upper bounds that never track that change can be attained.

## Binary necessary conditions

At a profile with $j$ ones and the other bids zero, put $r_j$ for the rebate to a bidder with $j-1$ high opponents. The $j$ high bidders receive $x=r_j$ each and the other $n-j$ receive $y=r_{j+1}$. One may pad the sequence at unused positions. The budget is zero up to and including $j=m$, hence $r_{m+1}=0$. For $m<j\le n$ the budget and just the first $s$ surviving ranks give

$$
jx+(n-j)y\le1,\qquad
\begin{cases}
jx+(s-j)y\ge T & j<s,\\
sx\ge T & j\ge s .
\end{cases}
$$

These are the `Weak` constraints. Other choices of survivors will be recovered during construction.

For $s>0$ set $t=T/s$ and $b=1-nt$. The last rank count $j=n$ forces $b\ge0$. Work first with general budget $nt+b$, target $st$, and nonnegative $t,b$. Put $z=\max(0,t-x)$. If $j\ge s$, the deficit $z$ must vanish. At $j<s$ and $z>0$ the payment to the other bidders must be at least $t+e$ with

$$
e=\frac{jz}{s-j},\qquad (n-s)e\le b .
$$

The second constraint follows from the budget at $j$. The same payment becomes the high rebate at $j+1$, whose budget forces a new deficit $w$ at $j+2$ satisfying

$$
(j+1)e-b\le (n-j-1)w.
$$

A zero deficit requires no further premium. If $j+1=n$, the last inequality simply bounds $e$.

## A finite formula

Define $R_j$ as a finite set of triples $(A,X,Y)$ with nonnegative entries expressing $Az\le Xt+Yb$. For $j\ge s$ use only $(1,0,0)$. Otherwise include $(1,1,0)$ and $((n-s)j,0,s-j)$, and for every triple of $R_{j+2}$ include

$$
\big(j(j+1)A,\ (s-j)(n-j-1)X,\ (s-j)(A+(n-j-1)Y)\big).
$$

The last operation eliminates $e,w$ in the necessary conditions. Thus the number of inequalities grows at most linearly with the number of ranks. The formal recursion has a fuel parameter, set to $s+1$ to reach a terminal count. It uses real arithmetic and a finite minimum. The rational script implements the arithmetic separately.

At $k=m+1$ the initial deficit is $t$. Putting $b=1-nt$, every row becomes $(A-X+nY)t\le Y$. This yields

$$
T^*=s\min\left(\left\{\frac1n\right\}\cup
\left\{\frac{Y}{A-X+nY}\ \middle|\ (A,X,Y)\in R_k,\ A-X+nY>0\right\}\right).
$$

For $s=0$ the empty set forces $T=0$ for any nonnegative target. `complete` proves that a rule exists exactly for nonnegative targets $T\le T^*$ in the stated nonnegative domain.

## Attainment

Suppose all rows hold. Start with $z=t$ at $k$ and use the pair $t-z,t+e$ at $j$. If $n-j-1>0$, set

$$
w=\max\left(0,\frac{(j+1)e-b}{n-j-1}\right).
$$

Otherwise use $w=0$. In this last case a row with positive $A$ at $j+2$ forces $(j+1)e\le b$. The transformed inequalities imply all the rows at $j+2$ for $w$. In particular $0\le w\le t$. The following pair at $j+1$ is $t+e,t-w$. Continue at $j+2$ with deficit $w$. At a terminal count the deficit has vanished and all remaining rebates may equal $t$.

At $j$ the total promised is $nt+(n-s)e$, which fits in the budget. Losing any $n-s$ payments costs at most $(n-s)(t+e)$, leaving at least $st$. At $j+1$, if $w=0$ both rates are at least $t$. If $w>0$, the budget is tight and the same loss bound suffices because $(n-s)e\le b$. Thus the recursion protects **all** survivor choices despite the relaxation on the upper-bound side.

Take $r_i=0$ for $i\le m+1$. Extend the binary schedule to arbitrary sorted opponent bids $u$ by

$$
F_r(u)=\sum_{j=0}^{n-1}u_j(r_{j+2}-r_{j+1}).
$$

A binary profile gives the intended two rates by telescoping. Every ranked bid vector is the sum of the first-$j+1$ indicator profiles with nonnegative weights $v_j-v_{j+1}$. Deletion at a fixed rank and summing a fixed set commute with this expansion, so all inequalities extend. Even negative increments of $r$ are harmless.

## Identities and stability

`Named` permits an arbitrary function of the bidder identity and the set of high opponent identities. It tests all orders of the labels and every $s$-element set of successful ranks at binary profiles. A mechanism on all real profiles with identity-dependent, own-bid-independent promises must pass these tests on restriction.

Average the payments over permutations of the labels. Swapping high ranks leaves the set of high labels unchanged. A low bidder who changes to high sees exactly the same high opponents. These two facts produce one sequence of averages with adjacent values $r_j,r_{j+1}$ at each count. Budgets, nonnegativity and payments to the first $s$ ranks survive averaging. The upper bound applies, while the anonymous construction works in the labeled binary model. `named_iff` therefore pins down the same value without assuming equal promises for equal bids in advance.

For the individual claim we work before averaging. At $k=m+1$ ones every high bidder gets zero, since changing their bid to zero would face a zero budget with the same opponents. Let $L=n-k$, $c=s-k$ and suppose $0<c<L$. Every set of $c$ low bidders must receive at least $T$ in total. Fix a low bidder with payment $x$. Selecting the cheapest $c$ of the other $L-1$ bidders, then selecting the cheapest $c-1$ and the fixed bidder, gives

$$
(L-1)T\le c(1-x),\qquad
(L-1)T\le (L-c)x+c-1 .
$$

Thus at $T=c/L$ all low bidders must receive $1/L$. At a shortfall $\delta=c/L-T$ the possible deviations above and below $1/L$ are bounded respectively by $(L-1)\delta/c$ and $(L-1)\delta/(L-c)$. This local rigidity does not assert uniqueness of the entire rule.

## Regimes and checks

A terminal row at the start gives zero when $s\le k$. If $s>k$ every binding positive-denominator row has positive numerator. A propagated row with $X=0$ and $A>0$ forces a strict loss relative to $s/n$ when $s>0$. The first premium bound gives $T^*\le(s-k)/(n-k)$ for $s>k$. If $n-s\ge k+1$ that bound allows the next deficit to vanish, giving equality. For $k<s\le k+2$ the terminal count is at most two steps away and the exact formula reduces to

$$
T^*=\frac{s(s-k)}{n(s-k)+k\max(n-s,k+1)}.
$$

For instance $n=5,m=1,s=4$ gives $1/2$, strictly below the first ceiling $2/3$. `five_bidders` verifies this in Lean.

The [independent simplex tableau](../scripts/check.py) includes the direct budget constraints and every possible composition of survivors at each binary count. It uses exact fractions and an all-slack initial basis. The script compares 280 optima, including every parameter choice for $2\le n\le9$, then checks the constructed payments on 4,999 parameter and profile combinations with bids from zero through three. These tests check the implementation and examples. The parameter-uniform claims rely on the proofs.
