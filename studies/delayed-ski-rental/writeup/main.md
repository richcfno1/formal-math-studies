# Delayed purchase reports in randomized ski rental

## The questions

A buyer can exploit private randomness when the adversary must choose the season length in advance. When the adversary sees the purchase and can stop on that day, the advantage disappears. How much does the buyer gain when the adversary sees the purchase only after a delay? A second question asks how much control the reporting mechanism has over the buyer's optimal distribution.

We take the competitive criterion from [Grötschel, Krumke, Rambau, Winter and Zimmermann, *Combinatorial Online Optimization in Real Time*, ZIB-Report 01-16 (July 2001), §2.2, Definition 2.6, equation (2), p. 6](https://webdoc.sub.gwdg.de/ebook/e/2003/zib_2/reports/ZR-01-16.pdf#page=7). In their notation it is

$$
\mathbb E[\mathrm{ALG}(\sigma)-c\,\mathrm{ADV}(\sigma)]\le 0.
$$

We take the comparator to be the offline optimum on the realized input. The same page gives the ski-rental benchmark in Example 2.7. We introduce the delayed-report model and the inverse question here. The source does not state them.

For the model below, [`game_solution`](../lean/Main.lean) gives the optimal competitive ratio by a scalar equation with a unique crossing. It constructs a buyer and a distribution of finitely many stopping rules whose expected advantages meet at zero. [`optimal_iff`](../lean/Main.lean) identifies every optimal buyer. [`binary_channel_realization`](../lean/Main.lean) shows that the report mechanism can realize every feasible assignment of days to three categories. A mandatory day carries positive probability under every optimal law. An optional day carries positive probability under some and zero under others. A forbidden day carries zero under all of them.

A short example illustrates why a single formula for one chosen optimal buyer would miss part of the answer. Suppose the price is three and every report arrives one day late. Then the ratio is $3/2$. In order of purchase day the complete family is

$$
\left(\frac{u}{4},\,\frac12-\frac{u}{8},\,\frac12-\frac{u}{8}\right),
\qquad 0\le u\le 1.
$$

The first day is optional. With a suitable deterministic reporting rule we can keep the same ratio while making the first day forbidden. This distinction will follow from prices and calendar gaps.

## 1. The game

### Decisions and observations

The integer purchase price is $B=b+1$, where $b\ge1$. Each rental costs one. A nonempty season with final zero-based day $t$ has length $t+1$. The buyer chooses a threshold $i$, meaning that the first $i$ days are rented and day $i$ is the purchase day if it is reached. Costs are

$$
a_b(i,t)=
\begin{cases}
b+1+i & i\le t,\\
t+1 & i>t,
\end{cases}
\qquad o_b(t)=1+\min(t,b).
$$

The buyer has no observation except that the next day has begun. One can therefore interpret a private buying procedure by running it on the path of uninterrupted requests and recording its first purchase day. The formal object is a threshold law $p_i\ge0$ with $\sum_{i<n}p_i\le1$ for every finite $n$. Missing mass may be assigned to never buying. There is no bound on the last finite day with positive mass.

A report channel has a finite outcome set. Conditional on buying on day $i$, the outcome $a$ has probability $w_i(a)$ with $\sum_a w_i(a)=1$ and produces a report on day $R(i,a)=i+d_i(a)$, for a nonnegative integer lag. No signal precedes the purchase. There are no false positives. The channel and the purchase law are known to the adversary.

A pure stopping rule has a silent deadline $h$. It also specifies the actual final day $f(i,a)$, with the causality requirement

$$
 k<R(i,a)\ \Longrightarrow\
 \big(f(i,a)\le k\ \Longleftrightarrow\ h\le k\big).
$$

This is [`Causal`](../lean/Channel.lean). It makes the pre-report decisions agree with the silent path at every date. We allow full knowledge of $i,a$ upon receipt. Even this extra information does not change the worst action. Stopping on the report day is allowed. Both the silent path and the realized paths have finite lengths. They have no fixed common horizon across stopping rules.

For ratio $r$ write the expected deficit as $G_r(p;h,f)$. A positive deficit favors the adversary. With $P_n=\sum_{i<n}p_i$, the exact finite expression in [`gap`](../lean/Stopping.lean) is

$$
\begin{aligned}
G_r(p;h,f)={}&\sum_{i=0}^h p_i\sum_a w_i(a)
 \big[a_b(i,f(i,a))-r\,o_b(f(i,a))\big]\\
 &+(1-P_{h+1})[h+1-r\,o_b(h)].
\end{aligned}
$$

For $i>h$ the silence condition forces $f=h$, so the last term covers the entire tail including never buying. A robust plan has deficit at most zero for every causal rule. The comparator can depend on the realized purchase. The criterion bounds the ratio of expected costs, and it is generally inequivalent to bounding the expected ratio on each sample path.

### Why one silent deadline suffices to specify an attack

Consider the rule $f_h(i,a)=\min(h,R(i,a))$. For $i>h$ every rule agrees with it. For $i\le h$ the buyer has already bought by $f_h$, every causal rule ends at least that late, and the offline cost is nondecreasing. Hence $f_h$ maximizes the deficit for every $r\ge0$, simultaneously on all outcomes. This gives [`attack_worst`](../lean/Channel.lean) and [`robust_iff`](../lean/Stopping.lean). The attack itself only needs to recognize report arrival.

Write $G_r(h)=G_r(p;h,f_h)$ and introduce the loss

$$
L_{hi}=\sum_a w_i(a)\big[h-\min(h,R(i,a))\big].
$$

This measures the expected reduction in the offline season length before applying the purchase price cap. On $i\le k\le h\le b$,

$$
L_{ii}=0,\qquad L_{hi}\ge0,\qquad L_{hi}-L_{ki}\le h-k.
$$

The abstract pricing and policy results use only these three properties, collected as [`Law`](../lean/Prices.lean). They follow for every report channel by [`channel_law`](../lean/Channel.lean). The attack deficit for any $h$ is

$$
G_r(h)= h+1-r(1+\min(h,b))+
 \sum_{i=0}^h p_i\,[b+i-h+rL_{\min(h,b),i}].
\tag{1}
$$

Indeed, once the buyer purchases the adversary's decision affects only the comparator. The offline cost then uses the minimum of $h,b,R(i,a)$.

## 2. A finite system with a sharp charge for late mass

For the remainder of the note all matrix indices range from $0$ to $b$. Define

$$
D_{hi}(r)=
\begin{cases}
b+i-h+rL_{hi} & i\le h,\\
0 & i>h,
\end{cases}
\qquad
u_h(r)=(r-1)(h+1).
$$

For $h\le b$ equation (1) gives $G_r(h)=(Dp)_h-u_h$. If $x$ has total mass one on these $B$ days and is zero later, the deficit stays equal to $(Dx)_b-u_b$ for every $h\ge b$. Thus any nonnegative solution of $Dx\le u$ with unit mass gives a robust plan at $r\ge1$.

For necessity we must handle a plan with unbounded support. Compress it to $x_i=p_i$ for $i<b$ and $x_b=1-P_b$. This leaves the first $b$ inequalities unchanged. At silent deadline $H=2b+1$, a purchase with $i\le b$ has the same offline cost as at $h=b$. Every later purchase, including one beyond $H$, costs the buyer at least $2b+2$ instead of the $2b+1$ paid by the compressed buyer at day $b$. The comparator is $b+1$ on either path. Consequently

$$
G_r(H)\ge (Dx)_b-u_b+1-P_{b+1}.
\tag{2}
$$

[`tail_penalty`](../lean/Stopping.lean) proves this inequality directly by splitting a finite sum. The extra day in $H$ makes the charge strictly positive for every plan with mass past $b$. Using only $2b$ would miss the mass still renting then. We now have the exact feasibility test

$$
\exists p\ \text{robust at }r
\quad\Longleftrightarrow\quad
\exists x\ge0,\quad Dx\le u,\quad\sum_i x_i=1
\quad (r\ge1).
$$

No smaller ratio than one is feasible, as the row at $h=0$ already forces $r\ge1$. For every suboptimal ratio, [`finite_defeat`](../lean/Main.lean) finds a violating attack with deadline among $0,\ldots,b-1,H$.

## 3. Solving the finite problem by two recursions

The diagonal of $D$ is the strictly positive constant $b$. Its entries are nonnegative for $r\ge1$. The key bound on entries already present at $k$ is

$$
D_{hi}-D_{ki}\le(r-1)(h-k),\qquad i\le k\le h.
\tag{3}
$$

This follows immediately from the loss inequality. We use a decreasing order for the dual prices, followed by an increasing order for the purchase probabilities.

### Backward prices

Set

$$
 y_i=\max\left(0,\frac{1-\sum_{h>i}D_{hi}y_h}{b}\right),
\quad c_i=(D^\top y)_i,
\quad S(r)=u^\top y.
$$

Then $y_b=1/b$, $c_i\ge1$, and $y_i>0$ implies $c_i=1$. The last implication links a row price to the column with the same day index. For any feasible packing $x\ge0$ with $Dx\le u$,

$$
\sum_i x_i\le\sum_i c_i x_i=y^\top Dx\le S(r).
\tag{4}
$$

Equality makes every positive purchase column tight and every positive-price row tight. These are the finite-sum lemmas [`dual_bound` and `complementary`](../lean/Prices.lean). No LP solver is assumed.

### Forward probabilities

Choose a profile $a_i\in[0,1]$ subject to $a_i=1$ if $y_i>0$ and $a_i=0$ if $c_i>1$. A tie has $y_i=0$ and $c_i=1$. The tie coordinates can be chosen independently. Recursively set

$$
 F_i=u_i-\sum_{j<i}D_{ij}x_j,\qquad
 X_i=\sum_{j<i}x_j,\qquad
 x_i=\min\left(1-X_i,\frac{a_i F_i}{b}\right).
$$

Suppose the previous row is feasible and $X_i\le1$. By (3), contributions from previous columns grew by at most $(r-1)X_i$ while the budget grew by $r-1$. Hence $F_i\ge(r-1)(1-X_i)\ge0$, including the base case $F_0=r-1$. This proves feasibility and preserves the unit budget. If the final mass is below one, no truncation occurred. All positive-price rows are then tight, and all positive purchase columns have unit coverage. Equality in (4) follows, so [`fill_mass`](../lean/Fill.lean) gives

$$
\sum_i x_i=\min(1,S(r)).
\tag{5}
$$

In particular, feasibility is equivalent to $S(r)\ge1$. The Lean definitions implement each recursion by $B$ synchronous rounds. The triangular dependence fixes one more coordinate per round. For numerical evaluation, one backward pass and one forward pass suffice. With the loss table available each pass takes $O(B^2)$ real arithmetic operations.

### One crossing

The score is continuous by its finite construction. At one it vanishes. Buying on day $b$ alone works at $\bar r=1+b/(b+1)$, so $S(\bar r)\ge1$. The intermediate value theorem supplies $r_*$ in this interval with $S(r_*)=1$.

If a unit-mass plan is feasible at $r$, increasing the ratio to $s>r$ increases each row contribution by at most $(s-r)h$ and increases its budget by $(s-r)(h+1)$. All rows become strictly slack. Since $y_b(s)>0$, (4) is now strict and $S(s)>1$. Thus $r_*$ is unique, and feasible ratios are exactly $[r_*,\infty)$. This argument in [Threshold.lean](../lean/Threshold.lean) needs no monotonicity assumption on the whole function $S$. Bisection can use just the sign of $S(r)-1$.

### A distribution of attacks

Use deadline $h$ for $h<b$ and $H$ for the last row. Give each attack probability $y_h/\sum_j y_j$. For arbitrary $p$, (2) and transposition give the more informative inequality

$$
\sum_{h<b}y_hG_r(h)+y_bG_r(H)
 \ \ge\ 1-S(r)+\sum_i(c_i-1)x_i+y_b(1-P_{b+1}),
\tag{6}
$$

where $x$ denotes the compressed plan. This is [`weighted_bound`](../lean/Saddle.lean). At $r_*$ the right side is nonnegative, while every optimal buyer has nonpositive deficit against each constituent attack. This proves the saddle property for the deficit payoff. Moreover $y_b>0$ forces $P_{b+1}=1$ for every robust buyer at the optimum. All optimal laws really do live on the finite set.

## 4. Rigidity, freedom and the vertices

In this section $r=r_*$, $x$ is any optimal finite plan, and $y$ is the backward price vector.

### The last day is mandatory

Let $k$ be the last day with $x_k>0$. Column $k$ is tight by equality in (4). Its last term $D_{bk}y_b$ is at most one, whence $D_{bk}\le b=D_{kk}$. If $k<b$, (3) is therefore strict at column $k$ when comparing rows $b$ and $k$, since $r>1$. Summing with the weights $x_i$ gives

$$
(Dx)_b-(Dx)_k < (r-1)(b-k)=u_b-u_k.
$$

The last row is tight because $y_b>0$, contradicting feasibility at $k$. Thus $x_b>0$. Every proper prefix has mass below one, and the forward slack satisfies $F_i>0$. The same bound on $F_i$ applies to every optimal law, independently of how it was produced. A tight row must have $x_i=F_i/b>0$.

### The dual optimizer is unique

Let $z\ge0$ be any cover $D^\top z\ge\mathbf1$ with $u^\top z=1$. A positive $z_i$ forces row $i$ tight under $x$. By the last paragraph $x_i>0$, so column $i$ is tight under $z$. This forces $z_i$ to satisfy the same backward recursion as $y_i$ whether $z_i$ is positive or zero. Triangular uniqueness gives $z=y$ on $0,\ldots,b$. [`dual_unique`](../lean/Rigidity.lean) concerns the finite cover problem. It makes no uniqueness claim for arbitrary mixed stopping rules in the original game.

### The buyer's full set of choices

For any optimum define $a_i=bx_i/F_i$. Strict positivity of the denominator is essential. Feasibility puts $a_i$ in $[0,1]$. Equality in (4) forces one on positive-price days and zero on overcovered columns. In the reverse direction, every such profile gives an optimum by (5). The maps are inverse by [`encode_fill` and `fill_encode`](../lean/Policies.lean). Indeed, the budget truncation is inactive before $b$, and the last row is tight at $b$. At the threshold the forward equations reduce to $bx_i=a_iF_i$ on every day.

There is precisely one free interval coordinate per tie. They describe the set of laws bijectively. This is a triangular parametrization and need not be affine jointly in all coordinates. If a single coordinate varies while all others remain fixed, a segment results. Earlier coordinates stay fixed, the altered one varies linearly, and each subsequent equation preserves affine dependence. A nonbinary coordinate therefore witnesses a nontrivial convex decomposition. Conversely a binary profile requires, at each day, either zero mass or a tight row. In any nontrivial convex decomposition the same zero or tight equality must hold in both components. Induction on the day then forces both components to equal the original law. This proves [`vertex_iff`](../lean/Vertices.lean). In particular $k$ ties yield $2^k$ distinct vertices.

## 5. Comparing channels

Consider two loss tables $M\le L$ on the relevant triangle. Smaller loss means that the report tends to cut less off the offline horizon. Write $s_*$ for the ratio under $M$ and $r_*$ for the ratio under $L$. Feasibility transfers from $L$ to $M$, so $s_*\le r_*$. A precise equality test uses only the old prices $y$ at $r_*$.

$$
s_*=r_*
\quad\Longleftrightarrow\quad
D_M(r_*)^\top y\ge\mathbf1.
$$

For necessity, the new optimal cover also covers the old matrix at the common ratio. Its cost is one. Old dual uniqueness forces it to coincide with $y$. For sufficiency, a strictly lower winning ratio for $M$ would leave every row strictly slack at $r_*$. The old cover of cost one would contradict (4). This yields [`flat_iff`](../lean/Sensitivity.lean). In particular a strict decrease at an entry with a positive row price and a unit-covered column strictly lowers the optimum.

An error bound also holds without ordering the whole tables. If $M_{hi}-L_{hi}\le\varepsilon$ for all $i\le h\le b$ and $\varepsilon\ge0$, then

$$
s_*\le r_*(1+\varepsilon).
$$

At the old ratio the change costs at most $r_*\varepsilon$ per row of a unit plan. Increasing the ratio by that amount covers it by the strict-slack calculation. This is [`value_stability`](../lean/Sensitivity.lean).

### Constant lags

For lag $d$ the loss is $(h-i-d)_+$. At $d=0$ the threshold is $\bar r$. One way to see this is the terminal-price criterion [`terminal_critical_iff`](../lean/Lag.lean). The ratio is $\bar r$ exactly when every last-row entry at $\bar r$ is at least $b$. Then the single price $y_b=1/b$ suffices. Conversely, at $\bar r$ that price alone consumes the whole dual budget.

For $d<e$ and $d<b$, put $i=b-d-1$ and let $j$ be the first day at or after $i$ with positive old price. If $j=i$, column $i$ was tight and the last entry strictly drops. If $j>i$, the new column $i$ is strictly smaller than old column $j$ on each row at or beyond $j$. Both losses vanish there and $i<j$. Between $i$ and $j$ the prices are zero. The new column is undercovered in either case. Thus [`lag_strict`](../lean/Lag.lean) proves strict improvement at every step until $d=b$. For $d\ge b$ the entire table vanishes by `silent_limit`.

## 6. Prescribing the optimal days

### Deterministic screening

Choose a mandatory set $A\subseteq\{0,\ldots,b\}$ containing $b$. On $A$ use lag $b$. On the complement send the report immediately. We call these columns hidden and immediate, respectively. This is the channel `screen`.

An immediate column $i<b$ has last entry $b+(r-1)(b-i)>b$ at any critical ratio. Its coverage already exceeds one using just the terminal price. Hence it is forbidden. Conversely, if day $i$ has zero price under any channel, its hypothetical hidden column has coverage below one. To see this, compare it with the first positive-price column $j>i$. On every row $h\ge j$ its hidden entry $b+i-h$ is strictly smaller than $b+j-h+rL_{hj}$. Earlier rows carrying nonzero prices contribute nothing to either column. Column $j$ is tight, proving the claim. A genuinely hidden column consequently cannot have zero price.

The screening channel has positive prices exactly on $A$ and strictly overcovers every other column. Its optimal law is unique and supported exactly on $A$. The comparison results are [`dark_slack`, `bright_excess` and `screen_active`](../lean/Binary.lean).

### The gap formula

Let $d_1,\ldots,d_m$ be the lengths between consecutive one-based days in $A$ after adjoining the starting point zero. In particular each $d_j$ is positive and their sum is $B$. For a screened optimum, every contributing purchase column is hidden. If $i$ is an allowed day ending a gap of length $d$, the tight-row equation gives

$$
b x_i=d(r-1+X_i).
$$

Indeed, every intervening day with no purchase increases the available row budget by $r-1$ and reduces the contribution of the earlier purchases by $X_i$. At the start of the gap the previous allowed row is tight, or the initial budget is zero. Thus the quantity $r-1+X_i$ is multiplied by $1+d/b$ at each allowed day. It starts at $r-1$ and ends at $r$. We obtain

$$
P(A)=\prod_{j=1}^m(1+d_j/b),\qquad
r=(r-1)P(A),\qquad
r=\frac{P(A)}{P(A)-1}.
\tag{7}
$$

The construction in [Calendar.lean](../lean/Calendar.lean) counts elapsed days with `spanDays`, beginning at one. It proves $P(A)>1$ before using the quotient. If any robust buyer under any channel only buys on $A$ during the first $B$ days, compression to day $b$ preserves that constraint. Replacing its relevant columns by hidden columns only relaxes the inequalities. Formula (7) is therefore a universal lower bound for this restriction, even allowing later purchases or never buying. The screening channel attains it. Strict enlargement of $A$ strictly decreases the bound by [`strict_calendar`](../lean/Calendar.lean). In the product identity this corresponds to splitting one gap into two positive parts.

The two extreme calendars recover familiar quantities. Only the last day gives $2-1/B$. Every day gives $P=(B/(B-1))^B$ and ratio $1/(1-(1-1/B)^B)$.

### Introducing arbitrary optional days without changing the ratio

Choose a set $T$ disjoint from $A$. Keep the screened prices and ratio. At each $i\in T$ let $c_i^0,c_i^1$ be the coverage under those prices of its hidden and immediate columns, respectively. We just proved $c_i^0<1<c_i^1$. Use the conditional probability

$$
q_i=\frac{1-c_i^0}{c_i^1-c_i^0}
$$

for immediate reporting and $1-q_i$ for lag $b$. The interpolated column has coverage one. No other column changes. In particular all positive-price columns remain tight, so the old prices still satisfy the backward equations and the score remains one. The resulting threshold is (7), and the ties are exactly $T$. The assignments on $T$ vary independently. The channel is binary on each purchase day, with probabilities allowed to depend on that day.

[`inverse_design`](../lean/Synthesis.lean) proves the equality of the price vectors and ratios in this construction. [`binary_channel_realization`](../lean/Main.lean) gives the direct consequences for robust laws. Taken together with the gap formula this shows that every feasible three-way pattern can be realized at the lower bound for its mandatory calendar. For a channel with that pattern, the all-zero tie profile buys only on $A$, so (7) lower-bounds its optimum as well.

## 7. The sharp transition for uniform revelation

Suppose every purchase generates an immediate report with probability $q$ and otherwise a report at lag $b$. Then for $i\le h\le b$,

$$
L_{hi}=q(h-i),\qquad D_{hi}=b+(rq-1)(h-i).
$$

Define $q_c=1/\bar r=B/(2B-1)$. The full transition is proved in [Dropout.lean](../lean/Dropout.lean).

* **Below $q_c$.** The threshold satisfies $r_*q<1$. Every price is positive, since any zero-price column would be strictly smaller on the surviving priced rows than the next positive-price column. All rows are tight. Taking differences gives $b x_i=r_*-1+(1-r_*q)X_i$ and hence
  $$
  x_i=\frac{r_*-1}{b}\left(1+\frac{1-r_*q}{b}\right)^i .
  $$
  Summing these terms gives one. The optimal law is unique.
* **At $q_c$.** The last-row criterion gives $r_*=\bar r$. Its terminal price alone covers every column exactly. All $b$ earlier days are ties. There are $2^b$ vertices in the set of optimal purchase laws.
* **Above $q_c$.** The same terminal price strictly overcovers every earlier column. Only day $b$ can carry mass.

If $q<u$ and $q<q_c$, the threshold at $q$ is strictly smaller than that at $u$. Below the transition both tables have positive prices throughout, so decreasing revelation strictly drops a priced, tight entry. When $u$ is at or above the transition the terminal criterion gives the strict comparison. These statements explain both the value plateau and the exceptional ambiguity at its boundary.

### Small cases

At $B=2$ immediate reporting gives ratio $3/2$. For $q=1/2$ the geometric normalization becomes $r^2-7r+8=0$ with $1<r\le3/2$, selecting the smaller root. [`instant_two` and `half_signal_two`](../lean/Examples.lean) check the ratio and this polynomial condition.

At $B=3$ and constant lag one, take $r=3/2$. The coefficient matrix and budget are

$$
D=\begin{pmatrix}
2&0&0\\
1&2&0\\
3/2&1&2
\end{pmatrix},
\qquad
u=\begin{pmatrix}1/2\\1\\3/2\end{pmatrix}.
$$

[`tie_three`](../lean/Examples.lean) checks the critical point using prices $(0,1/4,1/2)$. All columns are tight. Inserting the profile $(u_0',1,1)$ into the forward equations gives the family displayed at the start with $u=u_0'$. Its vertices are $(0,1/2,1/2)$ and $(1/4,3/8,3/8)$. Screening the last two days instead has gap lengths two and one, so (7) gives the same ratio. It makes the first day forbidden and selects only the first vertex.

## 8. Checks, scope and related work

**Formal boundary.** All probability calculations used by the proof are finite sums for each silent deadline. The model permits arbitrary positive or zero masses consistent with the prefix constraints, arbitrary finite lag outcomes, and real conditional probabilities. Calculations use real subtraction in the matrix, costs and loss differences. The natural subtraction in the strict lag comparison uses $d<b$ to recover $b-(d+1)+(d+1)=b$. The purchase price one is excluded. The positive diagonal and the strictly positive forward slack protect the divisions that matter. The proof treats pure finite stopping rules and gives an explicit finite mixture as a certificate. It does not extend the game to endless seasons, partial pre-purchase signals, or correlated side information about the buyer's private random choices.

**Computational checks.** Initial experiments compared the two recursions with finite LP optimization. The included [standard-library rational checker](../scripts/check.py) works independently of those LP experiments. It computes actual costs by stopping on reports, checks early-row identities and the tail charge including never buying, and verifies dual and forward feasibility at rational brackets. At prices two and three a separate calculation checks twelve pairs of rational brackets. It enumerates vertices directly from raw stopping costs and the probability simplex, including one late purchase and a never-buy option. No triangular prices or loss matrix enter that calculation. The broader tests cover all 152 deterministic delay calendars up to price five after capping irrelevant lags, 64 additional random channels, and constant-delay ladders through price nine. For every one of the 120 disjoint three-way patterns up to price five it constructs the binary channel and tests all 340 resulting corners counted by pattern. The rational checks are regression tests. All general claims above rest on the Lean development, whose [audit](../lean/Audit.lean) exposes each definition, theorem type and theorem axiom set.

**Literature boundary.** The classical geometric equalizer at the silent endpoint is established prior work. See the [benchmark survey](https://webdoc.sub.gwdg.de/ebook/e/2003/zib_2/reports/ZR-01-16.pdf#page=7) and the [Cslib Lean development for randomized ski rental](https://www.cslib.io/cslib-frontier/CslibFrontier/DataStructure/Online/SkiRental/Randomized.html), which includes the sharp oblivious ratio. [Albers, Charikar and Mitzenmacher (2001)](https://doi.org/10.1006/inco.2001.3057) study delayed information and action on the algorithm side. [Dinitz, Im, Lavastida, Moseley and Vassilvitskii (2023)](https://arxiv.org/abs/2308.05067) change the feasible policy family by controlling tail risk. [Cardas, Perotin and Simon (2026)](https://arxiv.org/abs/2610.26214) send a stochastic signal about the horizon to the buyer. Here the adversary receives a signal about the purchase and can condition the realized horizon on it.

The search through 2026-12-26 considered ski rental, rent-or-buy, delayed feedback, limited observation, adaptive stopping, stochastic revelation and restricted purchase calendars. Sources, coverage limits and search terms are recorded in [metadata.json](../metadata.json). No prior resolution of the combined delayed-report and inverse questions was found. The literature search cannot establish priority. This is an AI-assisted technical note accompanying machine-checked code, without peer review.
