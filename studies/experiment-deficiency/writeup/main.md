# Reconstructing the feasible region from posterior ranks

## 1. The question

Suppose the hidden state is uniform on $n$ labels and a finite experiment produces a signal. A simulator has no data about the state. It may choose **any** signal law $q$ to make its joint distribution as close as possible to the true one. How does this optimal simulation error constrain the probability that two independent posterior draws agree?

Let $J_{iy}$ be the joint law, so every row sums to $u=1/n$. Write $w_y=\sum_i J_{iy}$. At signal $y$ of positive mass, sort the posterior into decreasing order $p_y$. Zero columns may use any ordered probability vector. Set

$$
m_i=\sum_y w_y p_{yi},\quad
d=\min_{q\in\Delta_Y}\frac12\sum_{i,y}|J_{iy}-u q_y|,\quad
c=\sum_y w_y\sum_i p_{yi}^2.
$$

Here $m_i$ is the mean mass of **rank** $i$. It is generally different from the mass of label $i$. Ranks below are numbered from 1. Lean uses zero-based indices. Raw tables, including zero columns, enter directly in [Main](../lean/Main.lean). In the raw collision sum a zero column contributes zero, proved by a separate branch in `collision_eq`.

### Exact answer

For $n\ge2$ a pair $(d,c)$ is possible precisely when $0\le d\le1-1/n$ and, with

$$
k=\min\{\lfloor n/2\rfloor,\lfloor n(1-d)\rfloor\},
$$

we have

$$
\boxed{\frac1n+\frac{n d^2}{k(n-k)}\ \le\ c\ \le\ \frac1n+d.}
$$

Every point is attained with at most $n(n+1)$ signals. The integer changes create genuine jumps in the lower limit as $d$ increases past $1-j/n$ for an active $j\ge2$. For example, at $n=4,d=1/2$ the minimum is $1/2$. Immediately to the right the list size is one and the right limit is $7/12$. At the endpoint $d=3/4$ the interval reduces to $c=1$.

The machine statements [table_frontier](../lean/Main.lean) and [attainable_interval](../lean/Phases.lean) use equivalent integer inequalities so that equality at a breakpoint is explicit. The input to the converse is a pair of real numbers. There is no rationality or divisibility hypothesis.

## 2. The simulator and its dual

Put $a_{yi}=w_y p_{yi}$, the ordered joint column. Since the signed errors have sum zero, half their absolute sum is the sum of positive parts. Within each column the reference value $u q_y$ is constant, so sorting preserves this sum. Then

$$
\sum_{i,y}(a_{yi}-u q_y)_+
\ge \sum_i\left(\sum_y(a_{yi}-u q_y)\right)_+
=\sum_i(m_i-u)_+.
$$

Equality holds precisely when there is no cancellation for any fixed rank. In detail, $u q_y\le a_{yi}$ for every $i$ with $m_i\ge u$, and $u q_y\ge a_{yi}$ for every $i$ with $m_i\le u$. Both inequalities apply at a tie. [Simulation](../lean/Simulation.lean) proves necessity and sufficiency.

These simultaneous brackets always permit a probability vector. If $m_i=u$ somewhere, take $q_y=a_{yi}/u$. All ranks tied there give identical columns of rank masses by monotonicity and equality of their sums. Otherwise choose the last rank $a$ above $u$ and the first rank $b$ below it. The two vectors $a_{yb}/u$ and $a_{ya}/u$ are ordered coordinatewise and their sums straddle one. A common interpolation coefficient gives a feasible $q$ between them. Thus

$$
d=\sum_i(m_i-u)_+
=\max_{0\le j\le n}\left(\sum_{i\le j}m_i-j/n\right).
$$

The last expression is also an operational certificate. Choose the list of the $j$ most probable states for each signal, where $j$ counts the ranks strictly above $u$. A correct list earns one, an incorrect list zero. Every fixed such action has prior reward $j/n$, and using the signal earns exactly $d$ more in expectation. Conversely, any reward array in $[0,1]$ with each action's prior reward at most $b$ earns at most $b+d$ when the signal selects an action. Apply its pointwise bound to the difference between $J$ and an optimal simulated law. [Decisions](../lean/Decisions.lean) indexes the selected actions by the signals. Any deterministic policy can be written this way by using its chosen reward column at each signal.

**Example.** Take four equally likely states and a binary signal with first-output probabilities $0,0,0,1$. The best simulator always outputs the second outcome, giving $d=1/4$. Sampling from the unconditional signal law gives $3/8$. This distinguishes optimizing the simulator from simply drawing an independent copy of the observation.

## 3. What the complete rank profile determines

The ordered probability simplex has vertices $v_j$ uniform on the first $j$ coordinates. Its decomposition is especially useful here,

$$
p=\sum_{j=1}^n \lambda_j(p)v_j,\qquad
\lambda_j(p)=j(p_j-p_{j+1}),\qquad p_{n+1}=0.
$$

Indeed the $i$th coordinate telescopes, and summing over coordinates normalizes the coefficients. Each coefficient is linear. For any real convex functional $F$ on the ordered simplex, Jensen's inequality in both directions of this construction gives

$$
F(m)\le\sum_y w_y F(p_y)\le
\sum_j\lambda_j(m) F(v_j).
$$

Both endpoints work simultaneously for all such functionals. For the lower endpoint use the single shape $m$. For the upper endpoint use shapes $v_j$ with weights $\lambda_j(m)$. For either construction reveal the shape together with an independent uniform cyclic relabeling. Every underlying label then receives average mass $1/n$, so these are valid posterior experiments with the required prior. Mixing the two constructions fills each scalar interval while preserving $m$. This argument is formalized in [Layers](../lean/Layers.lean) and [Realize](../lean/Realize.lean). The scalar result does not assert that several costs can be varied independently.

For $F(p)=\sum_i p_i^2$ the endpoint values reduce to $\sum_i m_i^2$ and $m_1$. The two gaps have direct interpretations,

$$
c-\|m\|_2^2=\sum_y w_y\|p_y-m\|_2^2,\qquad
m_1-c=\sum_y w_y\sum_i p_{yi}(p_{y1}-p_{yi}).
$$

The first vanishes exactly when every positive-mass posterior has shape $m$. The second vanishes exactly when each positive-mass posterior is uniform on its own support. Thus, for any prescribed ordered probability vector $m$, **every** $c$ in $[\|m\|_2^2,m_1]$ is attainable at the same simulation cost. See [Collision](../lean/Collision.lean).

## 4. Eliminating the profile without losing intermediate values

Let $S$ be a proper nonempty prefix of size $j$ separating the ranks at $u$. Allow ties on either side. If all ranks equal $u$, take a singleton. Its surplus over $ju$ is $d$. Necessarily $d\le(n-j)u$, since the complementary ranks together lose exactly $d$. Define the two-level shape

$$
a_i=\begin{cases}u+d/j&i\in S,\\
u-d/(n-j)&i\notin S.\end{cases}
$$

It has the same total mass on each side as $m$. Consequently $m\cdot a=\|a\|_2^2$. Expanding squares at the level of individual posterior shapes gives

$$
c=L_j(d)+\sum_y w_y\|p_y-a\|_2^2,\qquad
L_j(d)=u+d^2/j+d^2/(n-j).
$$

Also $c\le m_1\le u+d$. So far this gives necessary conditions. Attainability of both endpoints alone would leave a gap in the proof, because the simulation cost need not be affine under arbitrary mixing.

To fill the interval at this **same** $d$ and $j$, first try $m=a$. This works whenever $c\le a_1$. For a larger $c$, move the entire excess of the first block towards rank one, leaving the other block fixed. The final shape has first coordinate $u+d$, the next $j-1$ equal to $u$, and the same low block as $a$. Interpolate until $m_1=c$. The signs and total displacement are preserved, and $\|m\|_2^2\le m_1=c$. Section 3 now realizes the target. This is [face_fill](../lean/Faces.lean), followed by [sufficient](../lean/Frontier.lean).

To choose the best $j$ maximize $j(n-j)$ among $1\le j<n$ with $j\le n(1-d)$. The product increases up to the middle and is symmetric. The largest admitted integer no greater than $n/2$ therefore works. This proves the rule in Section 1, including the closed side of each step.

## 5. Inverse stability and equality

For any separating prefix $S$ of size $j$, the gap above the optimum splits exactly into two nonnegative terms,

$$
c-L_k(d)=L_j(d)-L_k(d)+\sum_y w_y\|p_y-a\|_2^2.
$$

In particular a cost within $\epsilon$ of the floor forces mean squared distance at most $\epsilon$ to the corresponding two-level shape. Equality requires an optimal list size and that exact posterior shape at every positive signal, up to permutations. The permutations must still average to the uniform prior. For $d>0$ this means each label belongs to the high block with total signal weight $j/n$.

At the upper endpoint $c=u+d$, every positive posterior is uniform on its support and no rank after the first exceeds $u$ in the average profile. The converse also holds. The machine statements [inverse_bound, floor_eq and ceiling_eq](../lean/RankEquality.lean) include tied ranks and zero signal weights.

## 6. Scope and sources

The weighted directed deficiency in [van Rooyen and Williamson, Section 4](https://arxiv.org/pdf/1402.4884#page=7) motivates this inverse problem. The source observation here is constant, the state prior is uniform, and the total variation convention is half the absolute sum. Taking a supremum over priors would give a different optimization. [Alvim et al., Theorem 17](https://homepages.dcc.ufmg.br/~msalvim/publications/2014-CSF.pdf#page=10) treats a different reward class allowing action-dependent offsets. The shared unit interval matters in Section 2.

The two-level optimization for fixed list size is closely related to generalized Fano inequalities. See [Sakai, Theorem 1](https://doi.org/10.3390/e22030288) and [Sason and Verdú](https://arxiv.org/abs/1701.01974). The objective here averages the squared posterior norm itself. The research question combines the optimizing simulator, all list sizes at once, and exact inverse realization, including possible jumps at a change of the optimal integer. The literature search did not settle global priority.
