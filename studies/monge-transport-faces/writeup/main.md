# A fixed-margin experiment for finite Monge transport

## 1. What the experiment measures

A shipping table has rows $0,\ldots,n$, columns $0,\ldots,m$, nonnegative supplies $a_i$ and demands $b_j$, and equal total supply and demand. A plan $P$ is nonnegative with these row and column sums. For real costs $C$ write

$$
V_C(L)=\min\{\langle C,P\rangle : P\text{ is a plan},\ P\ge L\},
\qquad \Phi_C(L)=V_C(L)-V_C(0).
$$

A quota $L$ is nonnegative and uses at most the available supply and demand at every row and column. All inequalities on tables are entrywise. The experiment observes the single real number $\Phi_C(L)$. Each observation uses the same margins. Earlier quotas are released before a new measurement. Equivalently one may first record the baseline and then subtract it from each constrained optimum. The query count is for excess values, with no separate information about the baseline supplied.

Adding $u_i+v_j$ to the cost adds the same amount to every feasible total, so these observations can only identify $C$ up to row and column terms. At an interior cut $x=(i,j)$, with $0\le i<n$ and $0\le j<m$, define

$$
w_x=C_{i,j+1}+C_{i+1,j}-C_{ij}-C_{i+1,j+1}.
$$

We call $w$ the curvature. The Monge hypothesis is $w\ge 0$. It is equivalent to the usual inequality for all rectangles by summing adjacent cells. Strict positivity of every curvature will only enter the lower bound.

[González-Sanz, Groppe and Munk](https://arxiv.org/pdf/2410.23146v4#page=9) study the cost identification problem on finite spaces. Their equations (5)–(8) cover the additive ambiguity, Monge costs and the monotone transport plan. Their [Corollary 2.13](https://arxiv.org/pdf/2410.23146v4#page=12) specializes the identification problem from observed total costs at distinct pairs of marginals. Here the varying input is a lower quota. We ask whether prescribing one common positive amount at selected single cells always yields an optimal-size design.

**Design theorem.** Suppose $a_i,b_j\ge h>0$ everywhere. Write $A_i=\sum_{s\le i}a_s$, $B_j=\sum_{t\le j}b_t$ and $d_x=A_i-B_j$. Define a target for each interior cut by

$$
T(i,j)=
\begin{cases}
(i,j+1) & d_x\le 0,\\
(i+1,j) & d_x>0.
\end{cases}
$$

The $nm$ targets are distinct. For two Monge costs the lists $\big(\Phi_C(hE_{T(x)})\big)_x$ agree exactly when the costs differ by row and column terms. Here $E_{uv}$ is one at $(u,v)$ and zero elsewhere. The linear measurement system on signed curvature arrays is bijective. Given data, its unique solution belongs to the Monge model exactly when each coordinate is nonnegative. Fewer than $nm$ excess values cannot identify even one strictly Monge cost within the strictly Monge class, including when each experiment prescribes an arbitrary feasible table of lower quotas.

In Lean the raw observations use `IsLeast` to express attainment as well as minimality. The results are `inverse_iff`, `target_injective`, `signed_solution`, `consistency` and `query_lower`. The upper bound covers equality $h=\min(\min_i a_i,\min_j b_j)$ without any lower bound on nonzero $|d_x|$.

## 2. A simultaneous extremum for every quota

Write $R_x(P)=\sum_{s\le i,t\le j}P_{st}$ for the northwest rectangle at a cut. It is bounded by $\min(A_i,B_j)$. The northwest plan $N$ attains every bound at once. Indeed, take mixed differences of $\min(A_i,B_j)$, allowing prefixes of length zero. For a row interval $(A_{i-1},A_i]$ and a column interval $(B_{j-1},B_j]$ the resulting cell is their intersection length. This is nonnegative, and telescoping gives the prescribed margins. The argument includes intervals of zero length.

This forward rule is classical. For recent details on its staircase geometry see [Nickel, Puerto, Ramoser and Torrejon, Algorithm 1 and Proposition 2.2](https://arxiv.org/pdf/2602.15151#page=6). In `MassGrid` the argument of `front` is a count. The cut coordinate $i$ therefore calls `front` with $i+1$. No predecessor of index zero is used.

Set $H^x_{st}=\mathbf 1_{s\le i,\ t\le j}$. The curvature of $-H^x$ is one at $x$ and zero elsewhere. A table of zero curvature satisfies $C_{ij}=C_{i0}+C_{0j}-C_{00}$ by two inductions. Hence $-\sum_xw_x H^x$ represents every cost of curvature $w$ modulo row and column terms. For any plans $P,Q$ this proves

$$
\langle C,P-Q\rangle=\sum_x w_x\big(R_x(Q)-R_x(P)\big).
$$

Consequently $N$ is optimal when $w\ge0$. For a quota $L$, apply this same construction to the **residual** margins and add back $L$. Denote the resulting plan by $F$. Every plan satisfying the quota has rectangle masses bounded by those of $F$. Write $U_i,V_j$ for the row and column prefix masses of $L$. The rectangle deficit paid at $x$ is

$$
f_x(L)=\min(A_i,B_j)-R_x(L)-\min(A_i-U_i,B_j-V_j).
$$

Each deficit is nonnegative because $F$ is also an unrestricted plan. We obtain the exact excess

$$
\Phi_C(L)=\sum_x w_x f_x(L).
$$

This is linear in curvature even when many plans optimize. In particular $L$ can be imposed at zero cost precisely when $f_x(L)=0$ on every positive curvature. The same proof gives feasibility and attainment without any compactness argument.

## 3. Dense probes and pointwise noise

Let $S_{uv}=\Phi_C(hE_{uv})$ and write $\rho_h(d)=(h-\max(0,d))_+$. Substituting a single cell into the deficit formula yields the coefficient

$$
K_{uv,x}=
\begin{cases}
\rho_h(d_x) & u\le i,\ v>j,\\
\rho_h(-d_x)& u>i,\ v\le j,\\
0&\text{otherwise}.
\end{cases}
\qquad S_{uv}=\sum_x w_x K_{uv,x}.
$$

For fixed $x$ the two opposite quadrants each have a single nonzero adjacent mixed difference at $x$. Their contributions add. If $\Delta$ denotes the curvature operator, then

$$
(\Delta S)_x=\lambda_x w_x,\qquad
\lambda_x=\rho_h(d_x)+\rho_h(-d_x)=h+(h-|d_x|)_+.
$$

Thus the normalization ranges from $h$ to $2h$. A tie doubles the response, and a nonzero separation smaller than $h$ gives a continuous interpolation. Dividing all mixed differences by $h$ would incorrectly estimate the curvature at such cuts.

Suppose a recorded table $U$ differs entrywise from $S$ by at most $e\ge0$. Then

$$
\left|\frac{(\Delta U)_x}{\lambda_x}-w_x\right|\le \frac{4e}{\lambda_x}.
$$

The four signed errors in the mixed difference can be chosen to add with the same sign. This proves sharpness for this local estimator under arbitrary entrywise perturbations. The formal witness in `noise_sharp` does not require the perturbed table to be generated by another cost. No minimax assertion about all possible inverse estimators follows from this witness.

## 4. Why a sparse set of cells suffices

Define $M_{xy}=K_{T(x),y}$. The data vector is $Mw$. Every diagonal entry is $h$. Let $y=(k,l)\ne x$.

* If $d_x\le0$ and $M_{xy}\ne0$, then $k\ge i$, $l\le j$, $d_y<h$ and $M_{xy}=\rho_h(d_y)$.
* If $d_x>0$ and $M_{xy}\ne0$, then $k\le i$, $l\ge j$, $d_y>-h$ and $M_{xy}=\rho_h(-d_y)$.

For the first statement the other possible quadrant of the target would have $k<i$ and $l>j$. Each prefix step is at least $h$, so $d_y\le d_x-2h$, which makes $\rho_h(-d_y)=0$. The other case reverses both axes. In each permitted direction, every grid step changes the signed gap by at least $h$ toward the opposite sign.

When $|d_x|\ge h$, every nonzero off-diagonal entry points to a cut with $|d_y|<|d_x|$. This would give a triangular reconstruction if the closer cuts had already been solved.

### The mutually dependent cuts

Put $q_x=(h-|d_x|)_+$. Consider $q_x>0$. By the two directional tests, any nonzero off-diagonal term must move exactly one grid step. Two steps would take the signed gap outside the permitted interval. The endpoint has opposite sign and $q_y>0$, and

$$
M_{xy}=q_y,\qquad q_x+q_y\le h.
$$

In particular a tie $d_x=0$ has no off-diagonal term in its row. In each row there is at most one neighbor with smaller index sum $k+l<i+j$ and at most one with larger index sum. This uses the specified choice of direction at $x$. These properties are `near_structure`, `arc_order` and `arc_unique`.

To see why order by absolute gap alone fails, take $a=(2,2,3)$, $b=(3,2,2)$ and $h=2$. The cuts $(0,0),(1,0),(1,1)$ have gaps $-1,1,-1$ and probe each other with coefficient one. Their principal matrix is

$$
\begin{pmatrix}
2&1&0\\
1&2&1\\
0&1&2
\end{pmatrix}.
$$

The middle row has only weak diagonal dominance. With other masses the off-diagonal sum can even exceed the diagonal. To get a middle row with two entries of size two, use $a=(3,3,4)$ and $b=(4,3,3)$ at $h=3$.

### A weighted maximum principle

Suppose $Mv=0$. If any close cut has a nonzero component, maximize $q_xv_x^2$ and break ties by smallest $i+j$. The maximum is positive. For an interfering neighbor $y$,

$$
4q_y^2v_y^2
\le 4q_yq_xv_x^2
\le (q_x+q_y)^2v_x^2
\le h^2v_x^2.
$$

A neighbor with smaller index sum satisfies the first inequality strictly. If the smaller neighbor is absent, its zero contribution is also strictly smaller than $h|v_x|/2$. The larger neighbor contributes at most $h|v_x|/2$. The two terms cannot cancel the diagonal term $hv_x$. This contradiction proves vanishing on all close cuts.

Now choose any remaining nonzero component of least absolute gap. Its off-diagonal terms involve only smaller absolute gaps, hence vanish. Its own diagonal forces that component to be zero too. This proves injectivity on **signed** arrays, and the equal finite dimensions give a unique solution for every real data vector. If two targets were identical, one could prescribe different values there, contradicting surjectivity.

## 5. The lower bound and adaptive observations

Fix any list of $k<nm$ feasible quota tables. Even when a quota contains many cells, its excess is a single linear functional on the curvature. The combined map to $\mathbb R^k$ has a nonzero kernel vector $v$. For a strictly positive curvature $w$, select

$$
t=\min_x \frac{w_x}{1+|v_x|}>0.
$$

Then $w+tv$ has strictly positive entries and agrees with $w$ on every excess in the list. Encoding $w+tv$ by rectangles produces a strictly Monge cost inequivalent to the original one.

The formal statement `query_lower` fixes a completed transcript $z$ and allows the chosen table at each coordinate to be a function of $z$. For a deterministic sequential procedure, fixing the previous answers fixes the next query. The same transcript therefore persists under the perturbation. This is a statement about exact real observations, with the dimension obstruction applied at a strictly positive curvature. It makes no lower-bound claim at every boundary point of the nonnegative cone.

## 6. Reading the optimal face from small probes

For any plan $P$, set $D_x(P)=\min(A_i,B_j)-R_x(P)$. The mass in the northeast quadrant is $A_i-R_x(P)$ and that in the southwest is $B_j-R_x(P)$. Weighting these two quantities by the two ramps gives the identity

$$
\langle S,P\rangle=\sum_x w_x
\left[\lambda_x D_x(P)+(h-|d_x|)_+|d_x|\right].
$$

If every nonzero $|d_x|$ is at least $h$, the second term vanishes. This separation always holds for some positive admissible $h$ because the set of strictly positive atom sizes and strictly positive prefix differences is finite and nonempty. Since $h\le\lambda_x\le2h$,

$$
h\big(\langle C,P\rangle-V_C(0)\big)
\le\langle S,P\rangle
\le 2h\big(\langle C,P\rangle-V_C(0)\big).
$$

All entries of $S$ are nonnegative. An unrestricted plan is optimal exactly when all its positive entries lie at zeros of $S$. Conversely, if $S_{ij}=0$, attainment of the probe gives an optimal plan carrying at least $h$ there. Thus the zero pattern is exactly the union of optimal supports. For two Monge costs, inclusion of zero patterns is equivalent to inclusion of optimal faces, including degenerate faces.

The separation hypothesis here cannot simply be dropped. The Lean example `large_pin_misses` uses supplies $(2,3)$, demands $(3,2)$ and cost $-1$ at the northwest cell with all other costs zero. The northwest optimum has mass one at $(1,0)$. Forcing two units there costs one extra unit, despite the cell being active. Forcing one costs zero. Both amounts are admissible for inversion.

## 7. Checks and scope

The Lean results apply to real transport plans. The forward quota theorem allows zero marginals and zero total mass. Positive common probes require all atoms positive. If a dimension is one, there are no interior cuts, and all costs are equivalent under row and column shifts. Indexing by `Fin (n+1)` and `Fin (m+1)` includes those cases. We assume the row and column orders are known. We do not address order discovery, sampling uncertainty or runtime for numerical linear solvers.

The independent [Python check](../scripts/crosscheck.py) enumerates tables for all positive integer margins of lengths two and three and totals at most seven. For each curvature support it minimizes costs directly before measuring the dense table. It builds the sparse matrix from unit-curvature experiments and inverts it with rational Gaussian elimination. It also checks simultaneous quotas and the optimal-support criterion when separated. The run covers 812 pairs of margins, 6,000 tables, 887 sparse systems including 34 with near coincidences, 7,868 inverse checks, 7,518 simultaneous quota checks and 7,688 face checks. No sample or numerical certificate enters Lean.

The priority search through 2026-12-26 included the repository catalog, arXiv and public work on inverse transport, Monge sensitivity and extremal dependence. Public search coverage of some specialist indexes was limited. The fixed-margin design theorem is a question formulated for this study. Its priority remains unverified. The technical notes and Lean source are distributed under Apache-2.0.
