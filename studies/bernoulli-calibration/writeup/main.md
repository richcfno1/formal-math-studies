# A dependence problem with a common worst law

## Scope and benchmarks

Fix a finite set $A$ of names, $n=|A|$. An outcome is a subset $S\subseteq A$ of triggered names. Write $K=|S|$ and $p_i=P(i\in S)$. Demand the prescribed margins exactly. There is no independence, exchangeability or common-factor hypothesis. The formal type `Law A P` represents expectation by a finite mixture of point masses on subsets. This is the ordinary probability model on a finite set. All calculations, including construction of the joint law, are finite.

For a loss measured in units of one trigger, define

$$
C_j=E[(K-j)_+],\qquad j\in\mathbb N.
$$

The initial call is the mean $\mu=\sum_{i\in A}p_i$. Calls vanish from $n$ onward. Write $u_j=C_j-C_{j+1}=P(K>j)$, so the mass at zero is $1-u_0$ and the mass at $j+1$ is $u_j-u_{j+1}$. We seek a **greatest** call curve among the laws passing additional linear tests. Every component must be maximized by the same law.

The use of fixed Bernoulli margins in portfolio comparison has a long history, including [Frostig](https://ideas.repec.org/a/eee/insuma/v29y2001i3p319-332.html). [Padmanabhan, Ahipasaoglu, Ramachandra and Natarajan](https://arxiv.org/pdf/2109.01591#page=12), Theorem 2.4 and display (2.8), optimize weighted count probabilities using the masses at each count and the individual participation masses. That formulation suggests a transportation interpretation of the feasibility inequalities below. The greatest-element theory of max-closed constraints is established in work such as [Dlask](https://doi.org/10.1007/s10479-024-05980-z). The proof here uses elementary linear elimination. Our classification asks how far that sign condition is forced **inside** the family of call curves realizable at fixed Bernoulli margins, and how to recover the dependence when it works.

## Which call curves are realizable?

In addition to the two endpoint conditions, the full test `Valid` consists of

$$
0\le u_{j+1}\le u_j\le1,\qquad
C_{|B|}+\sum_{i\in B}p_i\le \mu\quad(B\subseteq A).
$$

Indeed $|B\cap S|\le\min(K,|B|)$. Taking expectations gives the cuts. For checking a proposed curve, the strongest cut at each size uses the largest margins. The Lean construction retains all subsets to avoid choosing tie orders.

For the converse, remove a name $i$ with margin $x=p_i$. Set

$$
C'_j=\max(C_j-x,C_{j+1}),\qquad v_j=C_j-C'_j=\min(x,u_j).
$$

Imagine first assigning that name to outcomes of largest count, splitting the boundary count if necessary. The expression $v_j$ records the portion assigned among outcomes above $j$. This intuition is useful even before there is a joint law. For each remaining subset $B$, the cut for $C'_{|B|}$ holds by the original cuts for $B$ and $B\cup\{i\}$, one for each term in the maximum. The singleton cut gives $C'_0=\mu-x$. The complement cut gives $C'_{n-1}=0$. Define

$$
s_j=v_j-v_{j+1},\qquad
u'_j=u_j-s_j .
$$

Since $0\le s_j\le u_j-u_{j+1}$, we have $u_{j+1}\le u'_j\le u_j$. This proves the necessary shape constraints for the reduced system and shows $s_j$ is at most its mass at $j$, including $j=0$.

Inductively realize $C'$ on the remaining names. At count $j$ insert $i$ with conditional probability $s_j/P(K'=j)$, taken as zero if the denominator vanishes. The upper bound on $s_j$ makes the latter convention harmless. Old margins are unchanged. The new tail at $j$ is $u'_j+s_j=u_j$, which restores all calls by telescoping back from the terminal zero. The mean now forces the added margin to equal $x$. This proves `realization_iff` including degenerate marginals and the empty portfolio. The construction gives a concrete sampler by recursive conditional splitting.

## Finite calibration and exact optimization

A book consists of finitely many additional rows

$$
\sum_{i=0}^{n+1} a_i C_i\le b+d t .
$$

Here $t$ is an external parameter. The second terminal zero makes the last convexity inequality uniform. Call bounds, expected payoffs, tail bands and mass floors all fit. The definition `constraints` compiles the marginal conditions, explicit coordinate ceilings $C_i\le\mu$, slope bounds and convexity into the same format. For instance convexity is $2C_{i+1}-C_i-C_{i+2}\le0$.

Eliminate the final variable at each step. Rows with coefficient zero survive unchanged. For each pair of rows $U,L$ with final coefficients $u>0$ and $l<0$, retain $uL-lU$ on the remaining variables. This compares one lower bound with one upper bound. The process ends with scalar inequalities $0\le b+d t$, the predicate `Pass`. At fixed $t$ the feasible set is nonempty exactly when all these inequalities hold. To reverse the process pick the smallest of the upper bounds on the restored coordinate. It exists by boxing. Every lower bound is met by the pair comparisons. The Lean function `solve` gives this vector, which is truncated beyond the last strike before applying the lift.

For a feasible bounded-above parameter problem, a terminal row must have $d<0$. Starting at any feasible $t_0$, the allowed parameters above $t_0$ run through

$$
\left[t_0,\ \min_{d<0} b/(-d)\right].
$$

The endpoint is attained. In a static book, every $d=0$ before adding a query. To maximize $a\cdot C$, add $-a\cdot C\le-t$. Feasibility of the original book and the bound $\mu\sum_i|a_i|$ justify the endpoint computation. The result `exact_price` supplies a calibrated law at that price and `price_upper` proves the matching bound. A minimum follows by changing signs. This finite elimination method may generate many redundant rows and is intended for exact certificates, with no claim of polynomial complexity.

### Simultaneous optimization

Suppose every row has at most one strictly positive coefficient. The marginal constraints already have this property. In $uL-lU$ every remaining coefficient of $U$ is nonpositive, so only the possible positive position of $L$ can stay positive. Moreover each upper limit used during reconstruction is nondecreasing in the other coordinates. Induction now proves that restoring the largest possible coordinate extends the greatest partial solution to the greatest full solution. Apply `universal` for fixed $t$ and `parametric_top` at the endpoint. The resulting count distribution is unique. Joint laws with that distribution can differ.

For example, both signs of a tail constraint involve a difference of two calls and have the required form. A lower bound on the mass at $j+1$ uses $2C_{j+1}-C_j-C_{j+2}$. The same sign analysis in `query_top` supplies a greatest curve **among maximizers** when the objective has at most one negative coefficient, including a tail or a single positive count mass. Different objectives can have different maximizing faces.

Arbitrary signed rows still admit an instance test. Compute the coordinate optima one at a time with `ask`, and collect them in a vector. A greatest curve exists exactly when this vector satisfies the original finite system, including the marginal constraints. If the system is empty of feasible points the test automatically fails. This is `greatest_test` for a static book.

## Necessity of the sign condition

Normalize a test row by absorbing the known mean into the constant and setting terminal coefficients to zero. Call the row safe if, for every choice of margins, ordinary coordinate caps and threshold for this row, feasibility implies a greatest curve. A row with at most one positive entry is safe by the preceding argument.

For the converse, let every margin be $1/2$. Take $0<\delta\le1/(2(n+1))$. The family

$$
C_j=\frac{n-j}{2}-\delta j(n-j)+H_j,\qquad
0\le j\le n,\qquad H_0=H_n=0,\quad 0\le H_j\le\delta
$$

is entirely realizable. The unperturbed tail is $1/2+\delta(n-2j-1)$. Its consecutive differences are $2\delta$, enough to absorb the worst perturbation of the second difference. Every interior subset cut has slack $\delta j(n-j)\ge\delta$ before perturbation. The first and last slope restrictions follow from the size of $\delta$. The proof `room_valid` verifies all conditions before invoking the lift.

Let $C^0$ denote the unperturbed vector. Suppose $a_i,a_j>0$ at two distinct interior counts. Take the two feasible candidates $C^0+\delta e_i$ and $C^0+\delta e_j$. Use their componentwise maximum as the vector of strike caps and set the row ceiling to

$$
a\cdot C^0+\delta\max(a_i,a_j).
$$

Both candidates pass. Any common dominator meeting the caps must equal their maximum, which fails the row ceiling by $\delta\min(a_i,a_j)>0$. Thus even two candidates suffice as a certificate. This proves `unsafe_pair` and `safe_iff`. The caps matter for the quantifiers. A given row with two positive entries may happen to be redundant in a specific instance.

### From rows to payoffs

For any real function $f$ on the counts, summation by parts gives

$$
E[f(K)]=f(0)+(f(1)-f(0))\mu+
\sum_{j=1}^{n-1}(f(j+1)-2f(j)+f(j-1))C_j.
$$

`replicate` proves the pointwise identity by successive first differences and `realization_price` isolates the fixed part. Hence the universal safety criterion for an upper bound on $E[f(K)]$ is exactly one or zero positive interior second differences. This is `payoff_safe_iff`. The same identity also proves that, at fixed mean, call order agrees with convex order on the count.

## Shortfall and stability

Let $0<\alpha\le1$ be the mass of the upper tail. Choose a strike $j$ with $P(K>j)\le\alpha\le P(K\ge j)$. Select all outcomes above it and an appropriate fraction of the tied outcomes. For every scenario weight $0\le w\le1$ with $Ew=\alpha$ and every real deductible $z$,

$$
E[wK]\le \alpha z+E[(K-z)_+].
$$

The selection just described gives equality at $z=j$. Consequently averaging the worst $\alpha$ mass equals minimizing $z+E[(K-z)_+]/\alpha$ over real $z$, and an integer minimizer exists. This argument handles atoms directly, in line with the [general shortfall formulation](https://doi.org/10.1016/S0378-4266%2802%2900271-6). A greatest call curve therefore realizes the worst shortfall for every $\alpha$ at once.

Let $P,Q$ have equal mean and ordered calls, $C^P\le C^Q$. If every interior second difference of $g$ is at least $\kappa>0$, any test $0\le f\le1$ makes $2g+\kappa f$ convex. Thus

$$
\kappa(E_P f-E_Q f)\le2(E_Q g-E_P g).
$$

For indicator tests this bounds the total variation distance between the **count distributions**, using the supremum-over-events convention. It says nothing about distance between the joint laws of the individual names. `simultaneous` packages this bound, convex payoff optimization and shortfall optimization for a single calibrated law.

The factor two is sharp even at half margins. For $n\ge2$ take the base curve above and raise $C_1$ alone by $\delta$. With $g(k)=k^2$ the curvature is two and the payoff gain is $2\delta$. The loss of probability at count one is also $2\delta$. `no_variation_improvement` gives the strict violation for any smaller constant. Taking the raised curve as the strike caps makes it a common optimizer in that calibrated problem.

## Numerical checks

The [standard-library script](../scripts/check.py) compares a compressed elimination solver to enumeration of basic feasible laws on all subsets. The independent oracle chooses active calibration rows and supports of the probability vector, then solves the resulting systems by exact Gaussian elimination. It performs 62 feasibility checks and 292 objective comparisons on small portfolios, and checks another 84 joint lifts through eight names. It also compares 336 fractional tail selections to deductible minima and verifies seven sharpness examples. Every reconstructed law is tested for the original margins, total mass and all call values.

In the three-name half-margin example, convexity gives $2C_1-C_2\le3/2$ and $2C_2\le C_1$. Together with $C_1+C_2\le1$ these yield maxima $5/6$ and $1/3$, respectively attained by $(5/6,1/6)$ and $(2/3,1/3)$. Their simultaneous attainment would cost $7/6$. In contrast, $C_1\le7/10$ and $2C_2-C_1\le-1/10$ have the common optimum $(7/10,3/10)$. `compatible_caps` and `competing_caps` formalize these witnesses and their bounds. The script checks the examples independently of Lean.
