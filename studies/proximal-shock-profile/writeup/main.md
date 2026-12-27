# Last-iterate error as a weighted monotone fit

## 1. The optimization problem

How much can bounded perturbations at specified times increase the final objective of the proximal point algorithm? For a single perturbation at the beginning, [Taylor, Hendrickx and Glineur, Section 4.1.1, Theorem 4.1](https://arxiv.org/pdf/1512.07516v4#page=19) give the sharp bound $R^2/(4\sum_i a_i)$ and a one-dimensional worst case. Here the radii form a whole time profile.

Take any finite-dimensional real coordinate space, a finite-valued convex function $F$ and a minimizer $x_0$. A request consists of a step $a_i>0$ and a radius $R_i\ge0$. We maximize $F(x_N)-F(x_0)$ subject to

$$
x_i=\arg\min_z \left\{2a_i F(z)+\|z-x_{i-1}-e_i\|^2\right\},
\qquad \|e_i\|\le R_i .
$$

Allow arbitrary choices of dimension, function, minimizer, and errors. A first input in a ball of radius $R_1$ around the minimizer includes the usual initial-distance formulation. Later input errors may be correlated or chosen after observing earlier outputs.

A trace records each $x_i$ with a vector $g_i$ supporting $F$ at $x_i$. It reconstructs

$$
e_i=x_i-x_{i-1}+a_i g_i .
$$

These data describe the proximal model exactly. For any competing $z$, subtract the quadratic objective at $x_i$ from its value at $z$. The difference is

$$
2a_i\big(F(z)-F(x_i)-\langle g_i,z-x_i\rangle\big)+\|z-x_i\|^2.
$$

One implication follows at once. Conversely, if the affine support fails, move from $x_i$ a small positive fraction of the way toward a violating $z$. The linear decrease from convexity dominates the quadratic increase. The Lean proof selects a concrete fraction. For a given $e_i$ the corresponding $g_i$ comes from division by the positive step.

## 2. The scalar problem and its certificate

For a vector $z$ of candidate levels define

$$
D(z)=\sum_i(R_i z_i-a_i z_i^2).
$$

Its maximization over $0\le z_1\le\cdots\le z_N$ is weighted isotonic regression. Completing the square gives the data $R_i/(2a_i)$ and weights $a_i$. See [Geyer's notes on isotonic regression](https://www.stat.umn.edu/geyer/8054/notes/isotonic.html) for the classical pooling conditions. The nonnegative data ensure a nonnegative fitted curve.

The certificate used here consists of levels $t_i$, effective times $h_i\ge0$ and reserves $r_i$. It requires

$$
\begin{aligned}
&0=t_0\le t_1\le\cdots\le t_N,\qquad R_i=2h_it_i,\\
&r_0=r_N=0,\qquad r_i=r_{i-1}+h_i-a_i\ge0,\\
&r_{i-1}(t_i-t_{i-1})=0 .
\end{aligned}
$$

To construct one, select a nonempty prefix minimizing $\sum R_i/(2\sum a_i)$ and assign its mean as its level. After removing it, every remaining prefix has mean at least that level. This follows by attaching the removed prefix and using minimality. Recurse on the shorter list. With positive level use $h_i=R_i/(2t_i)$. The prefix inequalities give nonnegative reserves that vanish at the end of the block. A zero-level block has only zero radii and we take $h_i=a_i$ there. This handles internal exact steps without singular conventions.

For every feasible $z$, direct expansion and summation by parts give

$$
D(z)+\sum_i a_i(z_i-t_i)^2
=\sum_i a_i t_i^2+2\sum_i(r_i-r_{i-1})t_i z_i
\le\sum_i a_i t_i^2.
$$

The product $t_i z_i$ is nondecreasing. For $z=t$, the reserve vanishes wherever this product increases, giving equality. Consequently $t$ uniquely maximizes $D$, and loss of dual score bounds the squared weighted distance from $t$. We also have $\sum h_it_i^2=\sum a_it_i^2$. Write this common number as $V$.

## 3. A backward affine comparison

The main step is to turn the scalar certificate into a bound for every possible trace. Suppose at $y=x_i$ an affine minorant with value $k$ and slope $v$ is available,

$$
F(z)\ge k+\langle v,z-y\rangle \quad\text{for every }z.
$$

Write $x=x_{i-1}$, $a=a_i$, $h=h_i$, $g=g_i$, $e=e_i$, $r=r_{i-1}$, $s=r_i$ and $t=t_i$. Blend the minorant with the observed supporting plane, using

$$
u=\frac{a g+2s v}{a+2s}.
$$

Since $k\le F(y)$, the affine function with value $k$ at $y$ and slope $u$ remains a minorant. Its value at $x$ is $k'=k+\langle u,x-y\rangle$. There is an exact square completion,

$$
k'-r\|u\|^2+h t^2
=k-s\|v\|^2+s\|v-u\|^2+
\underbrace{h(\|u\|^2+t^2)-\langle u,e\rangle}_{B}.
$$

Indeed the mixed terms cancel by $2s(v-u)+a(g-u)=0$ and $r+h=a+s$. The local term $B$ is nonnegative because

$$
4hB=R_i^2-\|e\|^2+\|e-2hu\|^2.
$$

If $h=0$ then $e=0$ by the radius constraint, so $B=0$ directly.

Start with the observed supporting plane at the last output and work backward. At an empty trace use the zero slope at the minimizer. The reserve terms telescope. The final minorant evaluated at $x_0$ never exceeds $F(x_0)$. Thus

$$
 F(x_N)-F(x_0)+
 \sum_i \big(r_i\|v_i-u_i\|^2+B_i\big)\le V .
$$

Here $v_i$ is the incoming slope in the backward sweep and $u_i$ its replacement. This inequality controls near-worst traces. For example, if the gap is within $\epsilon$ of $V$, each directional error satisfies $\|e_i-2h_i u_i\|^2\le4h_i\epsilon$ and each term with $r_i>0$ gives $\|v_i-u_i\|^2\le\epsilon/r_i$. At exact equality all radii are used, including the zero ones, and the backward slopes agree across every positive reserve. These are necessary conditions. The proof does not require a general classification of all optimizers.

## 4. Attainment by nested coordinates

Set $\delta_j=\sqrt{t_j^2-t_{j-1}^2}$. In one coordinate per step take

$$
 F(x)=\sum_{j=1}^N \delta_j\max(x_j,0),\qquad x_0=0.
$$

At step $i$, use $g_i=(\delta_1,\ldots,\delta_i,0,\ldots,0)$ and $e_i=2h_i g_i$, then set $x_i=x_{i-1}+(2h_i-a_i)g_i$. Squared slope lengths telescope to $t_i^2$, so the inputs use the requested radii.

Why are the claimed slopes valid at the outputs, particularly if a zero-radius step moves a coordinate backwards? A positive $\delta_j$ means a strict level rise, hence $r_{j-1}=0$. At time $i\ge j$,

$$
(x_i)_j=\delta_j\left(\sum_{k=j}^i a_k+2r_i\right)\ge0.
$$

Later coordinates are still zero. Each hinge therefore admits the indicated slope. The Lean construction adds one coordinate by adjoining a new index to a finite type. Its induction invariant subtracts the squared level already allocated to previous coordinates from all remaining squared slope budgets. Coordinates with $\delta_j=0$ can be ignored.

With $r_N=0$, summing in the opposite order gives $F(x_N)=\sum_i a_i t_i^2=V$. Combined with the upper estimate, this proves simultaneous attainment in the primal and scalar problems. The result includes the empty schedule and all-zero budgets. A single pooled block recovers the initial-distance theorem by taking all later radii zero.

## 5. The line can be strictly easier

Consider unit steps with radii $(R,0,R)$. The fit is $(R/4,R/4,R/2)$, so the unrestricted answer is $3R^2/8$. We now give the exact answer in dimension one.

Write $u=g_2$, $v=g_3$. From the exact second step, $x_1-x_2=u$. Use the supporting lines to compare the function values along the order $x_0,x_2,x_1,x_3$. The first slope cancels, giving

$$
 F(x_3)-F(x_0)\le u e_1+v e_3-u^2-uv-v^2.
$$

When $uv\ge0$, put $a=|u|$, $b=|v|$. The right side is at most $R(a+b)-3(a+b)^2/4\le R^2/3$. When $uv<0$, minimality implies $u(x_2-x_0)\ge0$, hence $v(x_2-x_0)\le0$. Comparing $x_3$ directly to $x_0$ now gives the upper bound $v e_3-v^2\le R^2/4$.

The objective $F(x)=(R/3)\max(x,0)$ attains $R^2/3$ from zero with outputs $2R/3,R/3,R$. This proves a strict separation for every $R>0$. It also explains why reducing the whole error profile to a scalar hinge can miss the worst case.

## 6. The induced quadratic gain

Now fix step sizes and capacities $w_i\ge0$. Let $R_i=w_i|q_i|$ and charge $\sum_i w_i q_i^2$. At a zero capacity this forces a zero displacement. For positive capacities, setting $q_i=\|e_i\|/w_i$ realizes the usual weighted squared-error expenditure.

For $C>0$, the uniform bound $4(F(x_N)-F(x_0))\le C\sum w_i q_i^2$ holds exactly when

$$
\sum_{i=j}^N w_i \le C \sum_{i=j}^N a_i
\quad\text{for each }j.
$$

Indeed, by the scalar dual formula, for any feasible $z$,

$$
 C D(z)\le \frac{C^2}{4}\sum_i w_iq_i^2+\sum_i(w_i-Ca_i)z_i^2 .
$$

The last sum is nonpositive by summing suffix totals against the nonnegative increments of $z_i^2$ starting from zero. For necessity, choose $q_i=2$ and $z_i=C$ on an arbitrary suffix and set both to zero before it. Substitution gives precisely its suffix inequality.

When the total capacity is positive, a nonempty suffix maximizes the ratio of capacity to duration. The same switch test at that ratio makes the bound tight. The attaining objective for the resulting allocation follows from Section 4. For zero total capacity the only admissible displacements are zero. The coefficient equivalence in Lean is stated for $C>0$.

## 7. Verification boundaries

The source theorem concerns exact proximal steps. Our multi-error question uses one particular residual convention among several considered by [Barré, Taylor and Bach](https://arxiv.org/pdf/2006.06041#page=6). We impose an actual subgradient at the output and perturb the proximal input. A small objective error in the proximal subproblem need not provide this same certificate.

All inequalities and the exhibited attainment statements are Lean theorems. The least-squares interpretation follows by completing the square in the verified scalar score. The optional Python script checks pooling by a second method, enumerates contiguous partitions, checks the hinge trace by exact dot products, and tests the maximizing suffix on small schedules. Numerical performance-estimation experiments motivated the formula and are unnecessary for reproduction.

This study poses the profile and gain questions as extensions of earlier analysis. The search did not determine global priority. Neither the source theorem nor classical isotonic regression is claimed here as a new discovery.
