# Writing a tube and separating two readouts

## From memory curves to an inverse problem

Brokate, Dreßler and Krejčí [1, Sections 3–4] describe play on strings and the reduction of a given history to memory data. Krejčí [2, Chapter II, Proposition 2.5] gives the memory sequence description. We ask an inverse question with tolerance bands, nonuniform rates and a free terminal command. A related model-reduction problem [3] changes the bank itself. Both of our readouts use a fixed bank. These are self-posed questions. The literature search recorded in the metadata leaves priority open.

Consider a finite family of nonnegative radii $r_i$. Write $P_z(p)_i=\min(z+r_i,\max(z-r_i,p_i))$ and let $P_w$ apply these commands in chronological order. We assume regularity $|p_i-p_j|\le d_{ij}=|r_i-r_j|$ and, where the initial command matters, seating $|p_i-x|\le r_i$. The update preserves regularity by monotonicity of min and max under a common additive shift. It seats every state at the new command.

## 1. Inverting the tolerance bands

For arbitrary closed target intervals $[l_i,u_i]$, the compatibility test and the tightened endpoints are

$$
l_i-u_j\le d_{ij}\quad(\text{all }i,j),\qquad
L_i=\max_j(l_j-d_{ij}),\quad U_i=\min_j(u_j+d_{ij}).
$$

The test is necessary by regularity. Under the test the triangle inequality gives $L_i\le U_i$, and both endpoint vectors are regular. On regular states tightening preserves membership in the box. The empty family is vacuous.

Choose a failed coordinate of largest radius. For a low failure send $H=L_i+r_i$. For a high failure send $D=U_i-r_i$. Repeat until there is no failure. In the low case every inner radius $r_j\le r_i$ lands exactly on $H-r_j\ge L_j$ because $p_j\le p_i+r_i-r_j<H-r_j$. Every larger radius was already correct and stays correct because $H-r_j\le L_j$ and $p_j\le p_i+r_j-r_i<H+r_j$. Equal radii are corrected together. Reversing the inequalities handles a high failure. The next failure has strictly smaller radius and opposite sign. At most $n$ commands suffice.

The length bound is sharp even for exact targets. Take radii $0,\ldots,n-1$, start at zero and require $(-1)^i/2$ at radius $i$. A history must reach the contact on the prescribed side for the largest radius. At that contact the next smaller radius lies strictly on the wrong side of its target. Peeling contacts proves a lower bound of $n$, including the degenerate case $n=0$.

## 2. An ordered lower bound

Let $w$ be the algorithm's word and $v$ any successful history. Each leg $x\to z$ of $w$ can be paired, in order, with a separate nonempty consecutive block of $v$ from $y$ to $a$. The blocks start at the beginning of $v$ and may leave an unused suffix. For each block

$$
y\le x<z\le a\qquad\text{or}\qquad a\le z<x\le y .
$$

To prove this, maintain that each still failed component in the planned state is also failed in the competing state on the same side, with the competing command no further along in the required direction. For a low failure, a successful competing history must contain some $a\ge H$. Otherwise the lower clamp edge would always stay below $L_i$. At that contact all new failures of the plan are high failures at inner radii. Seating puts the competitor at least as high on every such component. This restores the invariant. The high case is symmetric. The typed relation `Traces` retains this ordering, which a length comparison alone would discard.

It follows that the plan fits in any common amplitude interval containing the initial and competing commands. It uses the fewest commands, and minimizes $\sum_k F(z_k-z_{k-1})$ simultaneously for every nonnegative subadditive toll with $F(0)=0$ nondecreasing outwards along each signed ray. Apply ray monotonicity and then subadditivity on each block. Any two plan words dominate one another, forcing identical legs by induction. Other minimum-cost histories can exist.

## 3. Near-optimal histories

Write $V_x(w)$ for the sum of absolute increments starting at $x$. A block $u,a$ starting from a seated state satisfies

$$
2|P_{u,a}(p)_i-P_a(p)_i|+|a-x|\le V_x(u,a).
$$

For one intermediate command $b$, project $b$ to $t$ on the segment from $x$ to $a$. Its displacement is half the triangle excess. Inserting $t$ does not change the direct update, and the clamp is nonexpansive jointly in command and previous state for the maximum norm. Induction removes the other intermediate points. For a matched block the endpoint overshoot $|a-z|$ is covered by $|a-y|-|z-x|$. Chaining the block bounds and paying for the unused suffix yields

$$
|P_v(p)_i-P_w(p)_i|\le V_x(v)-V_x(w).
$$

Thus even with free endpoints all distance minimizers produce the same terminal memory. Radius one, zero start and target $[1,2]$ attain the coefficient one by comparing $[2]$ with $[2+d]$ for $0\le d\le1$.

## 4. Causal implementation

Slot $k$ permits one increment in $[-d_k,u_k]$ with $d_k,u_k\ge0$. Every slot is used, holds are legal, and spare capacity expires. A packing assigns each leg a nonempty consecutive block with sufficient summed capacity in its direction. Trailing slots may be ignored. The ordered lower bound gives a packing whenever any successful legal history exists.

Move as far as possible toward the next waypoint, stopping there even if the slot has spare capacity. If the waypoint is reachable now, the remaining slots of its block can be prepended to the next block. Otherwise the residual leg fits the rest of that block. Conversely one can extend any residual packing back by the current slot. This proves the recursion `Clock.earliest` and the equivalence of packing with an empty pending list. Once the list is empty, hold. Monotone subdivision preserves each endpoint update and total travel. The controller has identical output prefixes for identical calendar prefixes.

Consequently a window containing $x$ and a bound $B$ on travel require just four tests. Check interval consistency, containment of plan commands in the window, $V_x(w)\le B$, and exhaustion of the pending list by the deadline. A feasible history is the causal drive of the plan. There is no claim that subdivision preserves arbitrary tolls.

## 5. Discrimination and the optimal face

Suppose the instance data other than weights and price are integral, with a bounded integer window. For the next argument omit the hard travel cap. Use a single threshold $0<t\le1$ throughout a history and set

$$
S_t(a)=\lfloor a\rfloor+\mathbf1_{\{t\le a-\lfloor a\rfloor\}} .
$$

The map is monotone, commutes with integer translations and fixes integers. It commutes with every play update and respects the one-sided rate inequalities and terminal box. On the finite set of commands, starting input and terminal coordinates, split $(0,1]$ at fractional parts. Use the right endpoint of each piece with its length as weight. This finite quadrature reproduces each original value from the snapped values and can include any prescribed threshold by an extra split. All weights are positive. Each increment keeps its weak sign, so the same rule reproduces absolute increments, hence total travel.

For any real vector $g$ and any real $c$, the score $g\cdot P_w(p)-cV_x(w)$ is therefore a convex combination of integer scores. Every feasible real history is bounded above by a feasible integer history. A real history is optimal exactly when all its snaps are optimal. The forward argument inserts an arbitrary threshold into the positive quadrature, the reverse averages again. If the integer optimum is unique, every real optimum has that same snap for every threshold, forcing equality coordinatewise.

The absolute contrast for weights $g,h$ is the maximum of the two scores for $g-h$ and $h-g$. Thus integer histories suffice for its maximum and for testing equality of outputs on all inputs. For $c\ge0$, restore initial regularity, seating and window membership. Take a maximizing snapped history and write its exact terminal vector by the first construction. The new plan is integral, contains at most $n$ letters, fits the window and admits a packing. Its travel cannot increase. Conversely every such short test meeting the target expands into a legal full history with exactly its score. In a window of $M$ integers this reduces the search to at most $\sum_{k=0}^n M^k$ words plus calendar tests. Selecting the best word may require the whole calendar.

A hard travel budget destroys the averaging argument. With radii zero and one, zero start, two slots of capacities two, window $[-2,2]$, and target zero on the first coordinate and $[-2,2]$ on the second, every feasible history ends at command zero. With budget three, any integral first command has magnitude at most one, giving second output zero. The commands $[3/2,0]$ have travel three and second output $1/2$.

## Checks and sources

`routes.py` compares a separate implementation with exhaustive state propagation on 3,000 sampled integer instances including repeated radii and outages. It finds 787 reachable instances. `scores.py` exhausts two command grids using scaled integer arithmetic on 1,000 samples with mixed signs and four slots. Both grids agree on feasibility and best linear score, with 802 feasible instances. The continuous conclusions are proved in Lean. The independent Nanoda record gives the checked targets, tool hashes and configuration. To reproduce it, export the listed targets from `Main` with `leanexport Main -- <targets>`, save the stream as `proof.ndjson` and run `nanoda_bin` on the recorded configuration outside the study tree.

1. M. Brokate, K. Dreßler and P. Krejčí, [Rainflow Counting and Energy Dissipation for Hysteresis Models in Elastoplasticity](https://users.math.cas.cz/~krejci/b19.pdf#page=12), European Journal of Mechanics A/Solids 15 (1996), Sections 3–4.
2. P. Krejčí, [Hysteresis, Convexity and Dissipation in Hyperbolic Equations](https://www.math.cas.cz/oldim/fichier/publication/archive/41/publication_pdf_20121227121133_11.pdf#page=65), Chapter II (1996).
3. J. Zhang, E. Merced, N. Sepúlveda and X. Tan, [Optimal compression of generalized Prandtl–Ishlinskii hysteresis models](https://www.egr.msu.edu/~xbtan/Papers/Journal/2015/Automatica-2015-CompressionPI-Operator.pdf), Automatica 57 (2015), 170–179.
