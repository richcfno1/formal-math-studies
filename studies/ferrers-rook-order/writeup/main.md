# Moving roots and comparing permutation hits

## Question and conventions

Fix a square of side \(n>0\) and an area \(0\le A\le n^2\). Among Ferrers boards with these parameters, is there one board maximizing all rook numbers, independently of the number of rooks? How rigid is the answer? Passing to full permutations gives a stronger question about every convex cost of the number of hits.

Number the columns and rows from \(0\) to \(n-1\). Column \(i\) consists of the \(b_i\) rows \(u\) with \(b_i+u\ge n\), where \(0\le b_0\le\cdots\le b_{n-1}\le n\). Write

\[
 M_b=\{b_i-i:0\le i<n\},\quad
 H_b(\sigma)=\#\{i:b_i+\sigma(i)\ge n\},\quad
 S_b(f)=\sum_{\sigma\in\mathfrak S_n}f(H_b(\sigma)).
\]

Braces in \(M_b\) retain multiplicity. The law under discussion has probability \(1/n!\) per permutation. The formalization uses the unnormalized real score \(S_b\) to avoid divisions. Convexity means \(\Delta^2 f(j)=f(j+2)-2f(j+1)+f(j)\ge0\) on the natural numbers.

Take any two multisets of the same cardinality and sum. Write \(M\succeq L\) if

\[
 P_M(t)=\sum_{x\in M}(t-x)_+\ \ge\ P_L(t)\qquad(t\in\mathbb Z).
\]

This is the integrated lower-tail description of convex order. Equal root sums mean equal areas as \(\sum M_b=A-\binom n2\).

## Results

**Order reversal.** If \(M_b\succeq M_c\), then \(S_b(f)\le S_c(f)\) for every convex \(f\). Equality holds exactly when \(M_b=M_c\) or \(\Delta^2 f(j)=0\) for every \(j\) such that \(j,j+2\) both occur as hits on \(c\). The second alternative means affinity on the attainable interval. In particular, for distinct comparable multisets all interior thresholds \(u\) of the upper hit law give strict inequalities for \(f(h)=(h-u)_+\).

**Extremal boards.** At each area there exists exactly one feasible multiset \(L\) satisfying the following condition. Some integer \(d\) has both properties

* every element below \(d\) is positive and has multiplicity one,
* every element above \(d+1\) is nonpositive and has multiplicity one.

Every \(M_b\) at that area dominates \(L\). A realization \(c\) of \(L\) therefore maximizes every convex score, with the preceding tie rule. A simultaneous minimizer is the strip of \(q\) full columns and, if needed, one column of height \(s\), where \(A=qn+s\), \(0\le s<n\). This board has only the two possible values \(q,q+1\) and their probabilities are determined by the mean \(A/n\). The line joining the cost at those two integers lies below the cost at every integer. This proves the lower bound even if the strip has just one attainable value. The formal proof transports the affine score using order comparison with the common maximum.

**Rook numbers.** A placement of \(k\) nonattacking rooks is a set of \(k\) columns and an injection into the rows landing inside the board. Let \(r_k(b)\) count these objects. The strip and \(c\) give lower and upper bounds for every \(r_k\). For any single \(k\ge2\) with \(r_k(c)>0\), equality at the top characterizes \(M_b=L\). The exceptions matter. The count for \(k=0\) is one, that for \(k=1\) is area, and a zero upper bound leaves no information.

**Stability.** Set \(E(M)=\sum_{x\in M} x^2\). For \(n\ge2\), any two boards of equal area, even incomparable ones, satisfy

\[
 \operatorname{Var} H_c-\operatorname{Var} H_b
 =\frac{E(M_b)-E(M_c)}{n(n-1)} .
\]

If \(M_b\succeq M_c\) and \(\Delta^2 f\ge 2\alpha\), then \(S_c(f)-S_b(f)\ge\alpha (n-2)![E(M_b)-E(M_c)]\). For the maximizing \(c\), every \(M_b\ne L\) loses at least \(2/(n(n-1))\) in variance. The gap equals this first level exactly when, for some feasible multiset \(W\) of size \(n-2\),

\[
 M_b=W\uplus\{x,x+2\},\qquad L=W\uplus\{x+1,x+1\}.
\]

For every \(n\ge3\) take \(W\) all zero and \(x=-1\). Both multisets are feasible, and \(L\) is the optimum at area \(\binom n2\).

## Proof

### A transform and a marked-placement count

The two basic identities are

\[
 S_b\left(h\mapsto \binom{t+h}n\right)=\prod_{x\in M_b}(t+x)
 \quad(t\in\mathbb N),\qquad
 S_b\left(h\mapsto\binom hk\right)=(n-k)!\,r_k(b)\quad(k\le n).
\]

For the first, induct on \(n\), then on area. The empty square gives one. When the shortest column is positive, subtract one from all heights and rotate every assigned row forward by one cyclically. Only the row wrapping around loses a hit. When the last column is full, moving it to the first position as an empty column also loses one hit under the matching column rotation. Both operations decrease area and preserve the claimed product after increasing \(t\) by one.

In the remaining case the first column and row zero are empty. At \(t=0\) both sides vanish. Otherwise delete that row and column. From an assignment on the smaller square with \(h\) hits there are \(n\) extensions in the permutation decomposition. Assign zero to the first column and swap that row with each possible row in turn, including itself. Exactly \(h\) choices lose one hit. Their total weight is

\[
 (n-h)\binom{t+h}n+h\binom{t+h-1}n
 =t\binom{t+h-1}{n-1}.
\]

This matches the zero root and the shift of all remaining indices.

For the second identity mark \(k\) hits on a permutation. Restriction to their columns gives a placement. All injections from a fixed set of columns have equally many extensions, by composing with a row permutation carrying one injection to the other. Counting all permutations and injections gives \((n-k)!\) extensions. Lean also accommodates \(k>n\) by vanishing on both sides with truncated natural subtraction in the factorial.

### Feasibility, support and a local identity

A multiset is feasible exactly when every \(x\le0\) in it forces every integer from \(x\) through \(0\), and every \(x\ge1\) forces \(1\) through \(x\). For necessity, the root sequence starts nonnegative, ends at most one and can drop by at most one per step. Conversely, order the entries decreasingly. The forced levels prevent downward jumps greater than one. Adding back each index gives a nondecreasing sequence of heights between zero and \(n\).

The exact attainable interval is
\[
 0\le h\le n,\qquad x\le h<n+x\quad\text{for every }x\in M_b .
\]
For each column \(i\), exactly \(b_i\) assigned rows would hit a column of that height. At most \(i\) of them are earlier, giving \(h\ge b_i-i\). At most \(n-1-i\) later columns can contribute extra hits beyond \(b_i\). Conversely, reverse rows within each of the two blocks of lengths \(n-h,h\). The inequalities make the first block miss throughout and the second hit throughout.

Suppose \(M_b=W\uplus\{x,y\}\), \(M_c=W\uplus\{x+1,y-1\}\), with \(x+1<y\) and \(W=M_w\) itself feasible. The key positive identity is

\[
 S_c(f)-S_b(f)=(y-x-1) S_w(\Delta^2 f).
\]

On the binomial tests of the transform this follows from Pascal's identity twice and
\((t+x+1)(t+y-1)-(t+x)(t+y)=y-x-1\). The tests for \(0\le t\le n\) span all functions on \(0,\ldots,n\) by triangular elimination. This also proves that equal roots give identical hit laws.

Every strictly intermediate level between \(x,y\) already occurs in \(W\). Hence the support formula gives \(j\) attainable on \(w\) exactly when both \(j,j+2\) are attainable on \(c\). The local identity detects every curvature in the upper interval. It is essential here to keep the residual board \(w\) feasible.

### Routing the order through feasible steps

Call an entry removable if it is repeated, or if it is a nonpositive minimum or a positive maximum. Removing two such entries separated by at least two preserves feasibility. Their inward replacements already occur in the residue.

Suppose \(M\succeq L\) with \(M\ne L\). The difference \(D=P_M-P_L\) is nonnegative, zero in both tails, and has centered second difference equal to the multiplicity difference. It must be positive somewhere. Choose a maximal consecutive run of positive values \(x<t<y\). At each endpoint \(D=0\) and \(M\) has excess multiplicity. These entries are removable. Indeed, if an endpoint \(x\le0\) occurs only once in \(M\), it is absent in \(L\), so feasibility excludes all smaller entries of \(L\). Equality of the two potentials at \(x\) excludes smaller entries of \(M\) as well. On the positive side apply the same argument to \(\sum(z-t)_+\), whose difference also equals \(D\).

Move \(x,y\) inward by one. This subtracts precisely one from \(D\) throughout the run and leaves all other values fixed. Energy decreases by \(2(y-x-1)\), so induction reaches \(L\). The local law now proves order reversal. The attainable intervals expand along the route by the endpoint formula. The last step detects any nonzero curvature on the final interval, proving the tie rule. Taking \(f(h)=h^2\) telescopes the energy differences. For general costs subtract \(\alpha h^2\). A positive energy gap of two must arise from one step of distance two.

### Why the optimum is unique

Without specifying a target, repeat inward moves on any two separated removable entries until all removable entries lie on two adjacent levels. This is equivalent to the extremal condition above. To prove uniqueness, cancel common multiplicities of two distinct terminal multisets of equal size and sum. Interchange them if necessary so the minimum \(x\) of the first residue lies below the minimum \(y\) of the second. The maximum \(z\) of the first then exceeds \(y\), by equality of sums.

Both \(x,z\) are removable in the original first multiset. For example, if \(x\) occurred once, the second multiset omits it, forcing \(x\le0\) since it contains \(y>x\). Any still smaller entry of the first would be absent from the second by feasibility and would survive cancellation, a contradiction. The upper endpoint follows symmetrically. This contradicts terminality. All boards thus reach the same root multiset. Comparing any two to that common target proves the stated square identity even without comparability.

Finally \(\Delta^2\binom jk=\binom j{k-2}\) for \(k\ge2\). A positive upper rook count ensures an attainable value at least \(k\). After a strict root change the upper interval spans at least two steps, since even the empty residual square has a permutation. The last two-step interval therefore witnesses positive curvature. This proves strictness for each active rook number.

## Checks, scope and provenance

The staircase \((0,1,2)\) and the strip \((0,0,3)\) have equal area. The former has hit multiplicities \(1,4,1\) at \(0,1,2\), while the latter always gives one. The formal example checks the same permutation on both. The independent Python check uses reversed row coordinates, bit-mask placement counts and sorted partial sums for comparison. It checks all boards through size seven, 575 distinct multisets across sizes and 1,369 strict comparable pairs. These experiments test the definitions and provided attempts at refutation.

The classical context is J. R. Goldman, J. T. Joichi and D. E. White, *Rook theory I. Rook equivalence of Ferrers boards*, Proc. Amer. Math. Soc. 52 (1975), 485–492. See [K. Barrese, A Graph Theory of Rook Placements, pp. 3–4, Theorem 1 and Corollary 2](https://arxiv.org/pdf/1812.00533#page=4). Their falling-factorial product is equivalent to the two identities by binomial convolution. Our entries reverse the root-vector sign. The four-column example \((1,2,2,4)\) gives \((1,1,0,1)\) here, checked by `source_four`. The entire proof starts from the finite definitions. No external product formula is an assumption.

Searches for related results on majorization, hit distributions and extremal rook numbers did not resolve priority. The conclusions apply to Ferrers boards in squares. General bipartite graphs and a converse to order reversal lie outside this study. These are AI-generated research notes without peer review.

For the Lean proof read `RHChart` and `RHFactor` for the transform, `RHSupport` and `RHRoots` for support and feasibility, `RHOrder` through `RHFinal` for the multiset argument, `RHPairing` through `RHCompare` for score comparison, `RHPlacements` and `RHRooks` for actual counts, then `RHMinimum`, `RHStability`, `RHBand` and `Main`. The [audit](../lean/Audit.lean) prints the definitions and checks all named theorems.
