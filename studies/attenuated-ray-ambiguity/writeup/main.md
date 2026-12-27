# Measuring the invisible part of a lattice image

## 1. Observation model and example

A point $(n,y)$ consists of a time row $n\ge0$ and a transverse coordinate $y\in\mathbb Z$. An image $F$ has rational values and vanishes outside a finite mask $S$. All its rows occur by time $N$. A channel $d=(s,t)$, with integer shift $s$ and nonzero rational gain $t$, acts by the causal recursion

$$
(R_d F)(n,y)=F(n,y)+t(R_d F)(n-1,y-s)
$$

with zero prehistory. A packet $[d_1,\ldots,d_r]$ feeds the entire output of each stage to the next. At time $N$ record the final row of **each** stage. A plan runs several packets on the same input. We require that no channel pair occurs in two different packets. A packet may repeat a channel any number of times, and different packets may have the same slope at different gains.

For a single register the terminal value is the weighted sum along a backward lattice ray. At stage $j+1$ of a constant packet it is

$$
\sum_{i=0}^N {i+j\choose j}\,t^i F(N-i,y-is).
$$

Indeed the first stage weights a sample by $t^i$. Feeding this into one more register replaces the coefficient at each age by a prefix sum after factoring out the common power. Pascal's identity gives the next binomial coefficient. [Moments](../lean/Moments.lean) proves the displayed formula from the register recursion. Repeating an independent copy of an ordinary sensor would merely repeat its data.

On six rows of width nine, run three packets. The first has two copies of $(1,1)$, the second has $(1,2)$, and the third has $(-1,1)$. The first packet measures ordinary sums and a first moment. The second measures a different weighting on the same rays. The third scans the opposite slope. Ten independent invisible parameters remain, as `mixed_capacity` verifies. Ten well-placed pixels suffice to complete the image. If one supplementary reading can disappear and another can be replaced, the minimum is thirteen suitably designed scalar readings.

All results concern identifiability over $\mathbb Q$. There are no nonnegativity constraints on the image, no bound on its intensity, and no tolerance on surviving packet data. The supplementary measurement **coefficients** can be nonnegative integers. The choice of a time coordinate restricts the steps to $(1,s)$. Spatially separated points on a fixed ray must form one consecutive run whenever we invoke directional convexity.

## 2. When can the cascades be combined?

Define $D_d$ by replacing the recursive output on the right with the input and changing the plus sign to minus. More explicitly,

$$
(D_dG)(n,y)=G(n,y)-tG(n-1,y-s).
$$

On the full causal space the two maps are mutual inverses. Shifts commute, hence so do all differences and all their inverses. In particular, for a list $l$ of channels, `weave` applies the differences in reverse stage order and `sweep` is its inverse. Neither definition discards tail rows.

Call a sequence terminated when it vanishes strictly after $N$. If $F$ is terminated and $R_dF$ vanishes after some later time, it already vanishes from $N$ onward. One can walk backward from the zero tail because $t\ne0$. Conversely a zero row at $N$ forces the whole subsequent tail to vanish. Applying the remaining differences can extend support by at most their number. Induction now gives `readings` — for a terminated input, silence of a packet is equivalent to termination of its last register.

The essential issue is whether two independent, silent packets can be replaced by a single cascade for the purpose of computing the kernel. First suppose $D_dG$ and $D_eG$ are terminated and every row of $G$ is bounded on the right in its support. Let $d=(s,t)$ and $e=(u,v)$ be distinct. For $n>N$,

$$
tG(n,y-s)=vG(n,y-u).
$$

If $s=u$, the gains differ and this row vanishes. If $s<u$, any nonzero entry implies another nonzero entry $u-s$ positions to its right, contradicting boundedness. The case $u<s$ is symmetric. Every finite image and every finite cascade applied to it has the required row bound.

Taking $G=R_dR_eF$ gives the combination rule for two different channels. Commute one register through a packet, applying this rule successively, then induct on the first packet. This permits repeated channels inside each packet since comparisons are only across packets. For the reverse implication, silence of a concatenated cascade gives silence of its prefix. Interchange the two products using commutation to get the other prefix too. Thus `packet_iff` characterizes the joint kernel by termination after a single sweep through the flattened list. The equivalence concerns zero outputs. The individual data records need not agree with the intermediate stages of the concatenation.

## 3. Geometry of support

For a channel $d$ write $v_d=(1,s)$. A single shrinking step replaces $S$ by

$$
S\ominus v_d=\{a\in S:a+v_d\in S\}.
$$

Iterate this along the flattened list $l$ to get $K$. Each step preserves convexity along all remaining directions, because it intersects the mask with a translate. If $G$ is supported in $S\ominus v_d$, the difference $D_dG$ is supported in $S$.

Conversely assume $G$ terminates and $D_dG$ is supported in $S$. Each nonzero entry of $G$ lies on a ray where $D_dG$ is nonzero at some earlier or equal time and at some strictly later time. The first assertion follows by following the recurrence back to the initial row, the second by following it forward to the zero tail. If that ray meets $S$ in a consecutive run, the entry and its successor must both be in $S$. This is the single-step shrinking lemma in [Masks](../lean/Masks.lean). Intermediate differences of a terminated sequence also terminate at some finite time, so one can iterate the lemma.

Together the two arguments show that every invisible image has the unique representation

$$
F=\left(\prod_{d\in l}D_d\right)G,\qquad \operatorname{supp}G\subseteq K.
$$

Uniqueness follows by applying the inverse sweep. The converse follows from the support inclusion and termination. This proves the dimension formula $|K|$ in [Parametrization](../lean/Parametrization.lean). For a rectangle shrinking removes one time row per register. The lower transverse endpoint increases by $\max(0,-s)$ and the upper endpoint decreases by $\max(0,s)$. The positive parts in the formula of the [overview](../README.md) account for empty intervals.

There is also a direct interpretation in image coordinates. The difference product leaves the first nonzero row of $G$ unchanged. Thus restriction of invisible images to $K$ is injective. Both spaces have dimension $|K|$, so the restriction is bijective. In the fibre of any consistent observation one can prescribe **arbitrary** values on $K$, then add the unique invisible difference needed to enforce them. The theorem `calibrated` gives existence and uniqueness.

## 4. The entire ambiguity zone

Starting from $K$, undo the shrinking steps in reverse order by adjoining the translate of the current set by $v_d$. Write $Z$ for the result. Support propagation shows that every invisible image is supported on $Z$. When every gain is positive the converse holds simultaneously at all sites. Start with $G(n,y)=(-1)^n$ on $K$ and zero elsewhere. After multiplication by the row sign $(-1)^n$, each difference step adds two nonnegative quantities, with a strictly positive coefficient on the shifted term. There is no cancellation. Hence one invisible image has support exactly $Z$.

It follows that each pixel outside $Z$ is uniquely determined. Inside $Z$ the single witness above makes every pixel change at once. Even if an inner mask $T\subseteq S$ has holes, restricting to images on $T$ preserves the entire old ambiguity space exactly when $Z\subseteq T$. The new mask need not be directionally convex for this test.

Computing a fresh core on an arbitrary mask with holes would be incorrect. The formal example `missing_middle` takes just $(0,0),(2,0)$ with intensities $1,-4$. A single channel $(0,2)$ has zero output at time two, yet no adjacent pair survives shrinking. The example also explains why termination alone cannot replace the geometric hypothesis.

## 5. Simultaneous calibration

Fix a finite list of $h$ possible surviving plans. Their identities become known only at decoding. Each plan determines its own subspace of invisible images. We want $m$ scalar measurements, all fixed in advance, each given by a weighted sum of pixels. For every plan and every sublist $J$ of surviving scalar probes we attain the exact residual dimension

$$
\max(0,|K|-|J|).
$$

Each linear functional can remove at most one dimension. To meet this lower bound at every step, consider all the residual spaces obtained from all previous probe sublists and all plans. From each nonzero space choose one nonzero witness. A row nonzero on every chosen witness removes one dimension from each nonzero residual space. The construction also keeps the coefficients small.

For $q$ witnesses, process the pixels one at a time, keeping every witness detected once its processed support becomes nonempty. At a new pixel a witness that is zero there imposes no additional restriction. Every other witness excludes at most one candidate coefficient, namely the one that cancels its current reading. Among $0,\ldots,q$ a coefficient remains. The Lean argument counts excluded rational values and compares the finite cardinalities. After $i$ probes there are at most $h2^i$ residual spaces counting repetitions. For $m>0$ all the resulting masks have coefficients in $[0,h2^{m-1}]$. For $m=0$ there is no coefficient requirement to check. This bound is sufficient and no optimality of the alphabet size is asserted. See [Rows](../lean/Rows.lean), [Drop](../lean/Drop.lean) and [Universal](../lean/Universal.lean).

## 6. Faults and necessity

An extra reading is a rational number or an erasure mark. Suppose at most $e$ readings are erased and at most $f$ of the others are replaced arbitrarily. Two candidate images compatible with the same received list agree on a common sublist of length at least $\max(0,m-e-2f)$. Delete the erasures and the positions charged to either candidate. The simultaneous rank formula proves sufficiency exactly when every core size is at most that length.

For the lower bound, fix any proposed linear measurements. Remove a prefix of $e+2f$ positions, or all positions if fewer exist. If one core is larger than the surviving suffix, there is a nonzero invisible image annihilated by the entire suffix. This image and zero have identical packet data. They can give the same received word by erasing up to $e$ prefix entries and splitting the remaining disagreements between their two replacement budgets. The induction `suffix_collision` constructs that word under the actual error predicate. This proves necessity for arbitrary rational linear measurements. When all cores are empty the surviving packets already determine the image independently of any failures on the extra probes.

## 7. Literature and finite tests

[Hajdu and Tijdeman, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/disctom8.pdf#page=4) give a switching-function expansion for ordinary line sums on rectangles. Their [2003 absorption paper](https://doi.org/10.1016/S0304-3975(02)00585-6) and [Algebraic Discrete Tomography, Theorem 3 and Remark 5](https://math.unideb.hu/sites/default/files/inline-files/dtbook.pdf#page=16) already give the weighted switching-function approach for directed absorption sums on boxes, including a unique expansion and a trivial-kernel test. The latter statement uses integer-valued images and the relevant absorption polynomials. In the present real-valued model a repeated channel within a packet supplies higher binomial moments. Independent copies of a single absorption sum would repeat the same constraint. We also allow masks convex along the active directions and choose the same calibration readings across plans. [Stolk and Batenburg](https://arxiv.org/abs/0906.0711) treat algebraic dependencies of discrete projections and convex domains. [Ceko, Hajdu and Tijdeman, Theorems 2.1–2.2](https://arxiv.org/pdf/2204.12349#page=4) analyze errors in the original line sums. Here the data consist of exact surviving cascades and a separate collection of fallible calibration readings. The focus is on the combination of weighted registers, the full ambiguity zone and a simultaneous optimal design. The search record does not establish priority.

The [independent check](../scripts/check.py) builds terminal-row projection matrices by directly advancing every register on point images. Rational elimination verifies the predicted nullity and injectivity after core pixels are appended. Across 420 mask and packet combinations there are 234 with nonzero ambiguity. The script separately checks the missing-middle counterexample. These checks do not enter the proof.
