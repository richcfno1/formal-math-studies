# Reading weights from shortest-path ties

## Experiment and identifiability

There are three pegs and a list $L$ of discs, largest first. Each disc has a fixed positive integer cost per move, independent of direction and pegs. A state gives the peg of every disc. Sizes prescribe the stack order, so all $3^{|L|}$ assignments are legal states.

Add a larger probe disc with price $w>0$. For every ordered pair $(x,y)$ of states of the original discs consider walks from $(0,x)$ to $(1,y)$. Write $T_L(w)$ for the number of pairs admitting a globally cheapest walk with one probe move and also a globally cheapest walk with two probe moves. Walks may repeat states. A pair contributes at most one, even if it has many minimizing walks. The unrestricted minimum is taken over all finite legal walks before classifying them by probe moves.

The inverse problem asks which part of the function $T_L$ determines $L$. We prove three results.

1. The complete positive spectrum, even reduced modulo three, determines the length and the ordered list.
2. Let $C$ denote the cost of moving the original perfect tower between distinct pegs. Given $C$, read only $w=C-d$ with $0\le d<B$. For $1\le B\le C$ recovery for every list of capacity $C$ is possible exactly when $C\le2B$. The decoder uses only residues modulo three.
3. If the number of discs is supplied, the corresponding uniform criterion becomes $C\le2B+2$. A pair of two-disc lists defeats every smaller width outside this range. Uniformity here ranges over all lengths, comparing lists of the same length. The result does not optimize widths separately for each particular length.

Both impossibility results hold even for full integer answers. These are contiguous windows anchored at the maximum price. No lower bound on arbitrary adaptive sampling is implied.

## 1. From legal moves to two costs

Denote the empty list by $\varnothing$ and prepending cost $u$ by $u::L$. Define

$$
C(\varnothing)=0,\qquad a(u,L)=u+C(L),\qquad
C(u::L)=a(u,L)+C(L).
$$

Call $a$ the digit at that disc. It is the additional price of one largest-disc move and one transfer of the smaller tower. The sum of the digits is $C$. In their original order each digit strictly exceeds the sum of all following digits, since $u>0$.

Let $K_L(x,p)$ be the cost to reach the perfect tower on peg $p$. The empty cost is zero. For state $(q,x)$ and largest price $u$, use $K_L(x,p)$ if $q=p$. Otherwise use $a(u,L)+K_L(x,r)$ where $r$ is the remaining peg distinct from $q,p$.

Why is this optimal? Recursively move the smaller discs to the remaining peg, move the largest disc, and transfer the smaller tower to the goal. If the largest is already at the goal, leave it alone. For a lower bound, the proposed function changes by at most the price on every legal edge. A smaller-disc edge reduces to the inductive statement. Across a largest-disc edge the other discs form a perfect tower on the third peg, so the two potential values can be compared using just the perfect-tower values $0,C(L)$. Summing along a walk proves the lower bound. The recursion and the certificate together establish the claimed perfect-tower cost as well. See [Corners](../lean/Corners.lean).

For the probe experiment two legal costs are

$$
D=K_L(x,2)+w+K_L(y,2),\qquad
V=K_L(x,1)+2w+C(L)+K_L(y,0).
$$

The first moves the probe directly and the second moves it via peg 2. The principal path estimate in [Geodesics](../lean/Geodesics.lean) says that any walk of cost $z$ with $k$ probe moves satisfies at least one of

$$
k=1+j,\quad z\ge D+jw
\qquad\text{or}\qquad
k=2+j,\quad z\ge V+jw
$$

for some $j\ge0$. To see why, erase the probe moves in any segment. This leaves a legal lower-disc walk and subtracts exactly the number of erased moves times $w$. Look at the first probe move.

* If it reaches peg 1, the lower discs are on peg 2 at that time. The initial segment and the projected remainder bound the two corner costs in $D$.
* If it reaches peg 2 and the final probe move is from 0 to 1, the lower discs are on peg 2 just before that final move. Project the preceding part to bound the first corner cost in $D$. Every earlier probe move costs extra.
* Otherwise the first and last probe moves go from 0 to 2 and from 2 to 1. Between them the projected lower walk must take the perfect tower from peg 1 to peg 0. This costs at least $C(L)$, giving the estimate for $V$.

Thus the minimum is $\min(D,V)$. For $w>0$ every optimal walk falls into one of the two classes with zero excess. Both classes occur exactly when $D=V$. The proof still allows zero prices on lower discs in this path theorem. On a zero-price probe even three moves can be optimal, as `zero_cost_exception` shows. Positivity of every original price enters the inverse problem.

## 2. A coefficient formula

Write $C=C(L)$. For distinct pegs $p,q$ introduce the integer

$$
S_{pq}(x)=C+K_L(x,p)-K_L(x,q).
$$

On inserting a disc of digit $a$, group the states by that disc's peg. The three branches reduce to a score of the smaller instance plus $0,a,2a$, respectively. For example, on peg $p$ the remaining targets are $p$ and the remaining peg. On the third peg the targets exchange places. In all cases the two smaller targets remain distinct. Induction therefore proves independence of the score distribution from the ordered pair of targets. In generating-function notation the distribution is

$$
\sum_x X^{S_{pq}(x)}=\prod_{a\in A(L)} (1+X^a+X^{2a}),
$$

where $A(L)$ is the list of digits. More precisely `average_eq` proves the corresponding unnormalized sum identity against an arbitrary function of a shifted integer. This avoids any assumption that the scores give distinct exponents.

The equality of the two walk costs is equivalent to $S_{12}(x)+S_{02}(y)=C-w$. The choices of $x,y$ are independent. It follows that

$$
T_L(w)=[X^{C-w}]\prod_{a\in A(L)}(1+X^a+X^{2a})^2.
$$

The formal [Histogram](../lean/Histogram.lean) implementation represents coefficients by functions $\mathbb Z\to\mathbb N$, uses shifts to multiply by each factor, and starts from the indicator of zero. Negative indices give zero. This detail matters when $w>C$. For $C>0$, $T_L(C)=1$ and all larger positive probes return zero. Thus two equal full spectra modulo three must have the same capacity. The empty list has capacity zero and gives the zero spectrum on positive probes. Identifiability with unknown $C$ is a statement about the whole function, without a finite search bound for an unbounded unknown price.

## 3. What an initial block reveals

The data of degrees $0,\ldots,B-1$ determine exactly the digits smaller than $B$, even if only residues modulo three are given. Indeed, a factor of digit $a$ leaves smaller coefficients unchanged. At degree $a$ it adds exactly two to the prediction from all smaller factors. This uses positivity, distinctness, and constant coefficient one. For a symmetric comparison, remove the common smallest digits of two lists until the first discrepancy. At its degree the coefficients differ by exactly two, and they agree at all earlier degrees. Putting back a common factor preserves this assertion because its other terms use only earlier coefficients. This is `first_disagreement` in [Separation](../lean/Separation.lean). The residue of a difference of two is nonzero modulo three.

The constructive version [Decoder](../lean/Decoder.lean) scans the degrees in increasing order. At $d$ compute the predicted coefficient from the digits already found. Insert $d$ when the observed and predicted residues differ. The invariant of `scan_exact` is that after $B$ steps the scan contains precisely the digits below $B$, stored in decreasing order. The zero-degree step never inserts a digit.

For $C\le2B$ at most one digit is missing. Indeed the sum of the entire tail after the leading digit is strictly less than $C/2$. Recover a missing digit by subtracting the visible sum from $C$. Once the full list is available, subtract the sum of the later digits from each digit to recover the price. The end-to-end correctness theorem is `decoder_exact`. The actual coefficients may be calculated by finite multiplication truncated to the requested degree. The Lean implementation uses recursive coefficient evaluation and establishes correctness without a running-time guarantee.

### Numerical example

Take prices $(4,3,2)$, giving digits $(11,5,2)$ and $C=18$. The first nine coefficients are the high-price window.

| Probe cost | 18 | 17 | 16 | 15 | 14 | 13 | 12 | 11 | 10 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Degree | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| Count | 1 | 0 | 2 | 0 | 3 | 2 | 2 | 4 | 1 |
| Modulo three | 1 | 0 | 2 | 0 | 0 | 2 | 2 | 1 | 1 |

The first unexpected coefficient occurs at degree two. The squared factor for digit two already predicts the count three at degree four. The next unexpected coefficient occurs at degree five. The visible digits now explain everything through degree eight. The missing digit is $18-5-2=11$, and the successive subtractions return $11-7=4$, $5-2=3$, and $2$.

## 4. Sharpness and knowledge of length

If $C>2B$, compare the lists $(C)$ and $(C-2B,B)$. Their digit lists are $(C)$ and $(C-B,B)$. Both have the prescribed capacity and agree in all degrees below $B$. At degree $B$ the second coefficient is two larger. This proves the converse, including the boundary case $C=2B+1$.

Suppose the lengths agree. The extra range to consider is $2B<C\le2B+2$. Both leading digits are invisible. Each remaining list has capacity at most $B$ since the leading price is positive. If a remaining list has at least two entries, all its digits are strictly below $B$. If it has one entry, an invisible entry must equal $B$. Equal lengths distinguish the empty remainder from this one-element case. The tail is therefore determined and the leading price follows from the capacity. The formal argument is `tail_equal` followed by `known_length`.

If $C>2B+2$, put $u=C-2B$. Compare $(u,B)$ and $(u-2,B+1)$. Both have strictly positive prices and length two. Their first different degree is $B$, where the first has two more ties. This establishes the sharp uniform criterion even when length is reported. The two impossibility constructions use exact counts, so the modulus has not caused the loss of information.

The interface `observations` counts optimal-walk predicates directly. For positive probes `observed_count` identifies it with the computable cost-equality sum `ties`. In `sameTests` the known degree zero is omitted since both coefficients are one. The results `threshold` and `fixed_threshold` are the two width criteria. The full-spectrum result `inverse_observations` uses only the walk-based counts.

## 5. Checks and context

[The finite check](../scripts/exhaust.py) builds legal neighbors by scanning for the exposed disc on each peg. Dijkstra's algorithm carries the set of optimal probe-move counts at each vertex. With positive prices each predecessor is processed first. For one through four discs with prices in $\{1,2,3\}$ the test processes 2,460 sources and 61,320 ordered endpoint pairs, including 951 ties. A second calculation aggregates corner differences and compares the entire histogram with sparse polynomial products for 341 original lists of length zero through four with prices in $\{1,2,3,4\}$. It covers 1,727,605 ordered lower-state pairs and 5,510 positive high-price probes. Both an independent triangular division and the residue scan return all the lists. The script tests 80 equal-length collision examples separately. It also generates every positive price list of capacity 1 through 40 by iterating over possible tail capacities. Across these 2,256 lists it tests all 3,280 combinations of capacity, width, exact or modular measurement, and known or unknown disc count against the two predicted thresholds.

[Romik, §2, preprint p. 5](https://arxiv.org/pdf/math/0310109#page=5) analyzes the two alternatives for arbitrary states in the unit-cost graph. [Hinz et al., Theorem 3.5](https://doi.org/10.1016/j.ejc.2004.04.009) relate a fixed vertex's unweighted shortest-path ties to Stern’s sequence. [Hinz and Mehiri, Theorem 1](https://arxiv.org/pdf/2605.16956#page=3) study weighted perfect-to-perfect transfer allowing the unused peg to affect the price. The present model fixes one price per disc and varies the extra disc's price. The reverse question concerns aggregate ties as a function of that price, including the effect of missing lower-price probes. These results do not cover peg-dependent prices, count individual minimizing walks, or address noise in the measured counts. The search record in [metadata.json](../metadata.json) does not establish priority.
