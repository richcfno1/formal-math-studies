# Simultaneous stability under changes of preference

## 1. Four questions

When several reports describe the same market, a common stable marriage must withstand every report. The intersection of their fractional stable matching polytopes might contain assignments with no such interpretation. [Gangam, Mai, Raju and Vazirani](https://arxiv.org/pdf/2601.07959#page=36) study this intersection in §4.4, LP (2). Their Lemma 35 compares two interval roundings by observing that perfect matchings agreeing on all but one row must agree everywhere. Theorems 24 and 25 and Figure 11 show a sharp transition for the *numbers* of changed lists on the two sides. Theorem 26 also treats families of reports.

This study asks four related questions.

1. Which **locations** of bilateral changes guarantee that every rounding can be synchronized?
2. Which guarantee a common convex decomposition, allowing a completely different selection of stable matchings?
3. How can many reports be joined when the permissible locations vary from comparison to comparison?
4. Away from such guarantees, how large can the denominator of a unique common fractional assignment be?

The first two questions quantify over *all* pairs fitting a given mask. In the second, our equivalence assumes two available auxiliary worker rows. The third concerns a sufficient condition on the report family. The fourth has an exact answer for an explicit cyclic class. The questions and refinements were formulated for this study. The [classical interval method of Teo and Sethuraman](https://doi.org/10.1287/moor.23.4.874) and the preceding work on robustness supply the starting point.

## 2. Market, support and quantiles

Use two copies of the same finite set \(V\), the workers and firms. A profile has scores \(A_i(j),B_j(i)\) in the natural numbers, smaller being preferable. Each list is injective. Every partner is acceptable. An assignment is a permutation \(p\) from the worker copy onto the firm copy. Stability means

\[
 A_i(p(i))\le A_i(j)\quad\text{or}\quad B_j(p^{-1}(j))\le B_j(i)
 \qquad(i,j\in V).
\]

There is no tie between distinct partners. This use of weak inequalities includes the assigned pairs automatically.

Fix an ordered commutative ring with a linear order and strictly positive products of positive elements. The main examples are the integers and the reals. Write \(u\ge0\) for the total mass in **each** row and column, \(x_{ij}\ge0\) for entries and

\[
 r_{ij}=\sum_{A_i(k)<A_i(j)}x_{ik},
 \qquad c_{ij}=\sum_{B_j(k)<B_j(i)}x_{kj}.
\]

`Fair` requires the prescribed row and column sums and all inequalities

\[
 \delta_{ij}=r_{ij}+x_{ij}+c_{ij}-u\ge0.
\]

These are precisely the fractional blocking constraints at scale \(u\). The score scales in distinct lists have no common numerical meaning. For \(u=1\), an integral permutation matrix meets these inequalities exactly when it is stable. For the implication used in the constructions, `atom_fair` works at any nonnegative mass. Addition of two feasible matrices adds their masses by `combine`.

**Why positive entries give exact equations.** In a single row,

\[
 \sum_j \big(2x_{ij}r_{ij}+x_{ij}^2\big)=u^2.
\]

Each unordered off-diagonal pair occurs with coefficient two by strictness. Sum over rows and repeat over columns. After subtraction of \(2u\sum x_{ij}\), the result is \(\sum 2x_{ij}\delta_{ij}=0\). All terms are nonnegative. This proves `tight`, the equality \(r_{ij}+x_{ij}+c_{ij}=u\) wherever \(x_{ij}>0\), without any division.

**Exactly which endpoints are included.** For \(0<t\le u\), allocate firm \(j\) to row \(i\) when

\[
 r_{ij}< t\le r_{ij}+x_{ij}.
\]

In a row the first ending at or above \(t\) exists, and its beginning is below \(t\). The intervals are disjoint in that row. At a selected cell, tightness gives

\[
 c_{ij}\le u-t<c_{ij}+x_{ij}.
\]

Thus the column test is reversed, including the other endpoint. Two workers cannot select the same firm. Finiteness makes this injection a bijection. The empty market has its empty permutation. If a pair strictly preferred each other to their selections, their own intervals would finish before their selected partners' intervals. This would give \(r_{ij}+x_{ij}<t\) and \(c_{ij}+x_{ij}\le u-t\), violating feasibility. These are `rounding` and `slice_stable`.

The reverse endpoint convention matters at integral mass. A zero cell has no selected parameter and an integer cell of mass \(b\) takes exactly \(b\) integer parameters.

## 3. Localizing disagreement

For a comparison of \(A,B\) with \(C,D\), a worker moves edge \(ij\) when the set of partners ranked strictly above \(j\) changes. A firm moves the same edge when its set strictly above \(i\) changes. Mark the edge when **both** moves occur. The reversed comparisons may concern different alternatives. A profile pair `Fits` \(M\) when its marked edges are contained in \(M\). There is no restriction on edges moving at just one end.

The formal predicate `Forest` uses a permutation test. If \(p\) and \(q\) differ only at rows \(i\) where both \(i,p(i)\) and \(i,q(i)\) are mask edges, then they must be equal. In graph terms this excludes alternating cycles. Indeed the symmetric difference of unequal perfect matchings is a nonempty union of even cycles. Conversely alternating the edges of any simple cycle gives two bijections on the involved rows and columns. Complete both with the same bijection between unused rows and unused columns. This last completion need not respect the mask since there is no disagreement there. The graph interpretation here explains the definition. Lean uses the permutation criterion directly. `trim_row` and `flip_forest` give leaf reductions inside Lean.

Let \(x\) satisfy both profiles and compare their selections \(p,q\) at any single parameter \(t\). If \(p(i)\ne q(i)\), the worker's strict prefix at \(p(i)\) must have changed, since otherwise that same interval would still be selected. At firm \(p(i)\), the reverse test selects different workers. Its strict prefix at \(i\) must have changed as well. Apply this reasoning in both directions. It marks **all** differing edges and proves `change_at` and `synchronize`. The condition permits many agents on both sides to change preferences. For example a path of possible simultaneous changes may involve all participants.

For a family of reports indexed by any type \(\Omega\), take a root \(o\). `Linked` states that every predicate true at \(o\) and preserved along comparisons with forest marks holds at every report. This is the induction formulation of reachability. The index set itself need not be finite. The predicate “\(p\) is the row selection at \(t\)” propagates by uniqueness and synchronization. The result `simultaneous` holds even when a direct comparison of two distant reports has cycles.

### The exact obstruction at one assignment

With a nonempty report family, `exact_alignment` proves the equivalence of

* existence, for every \(0<t\le u\), of one permutation realizing all row selections at \(t\),
* identical order across reports of the positive partners of each row.

To infer the second property, take any two positive partners. Choose parameters witnessing their selection, using the right endpoints in a fixed profile. The earlier partner must have the smaller parameter in every report. For the converse, all strict prefixes at positive cells agree because excluded zero terms have no effect. Thus equality of orders on support is sufficient even if comparisons over the full lists contain many marked cycles.

### The exact universal test without auxiliary rows

Fix \(w>0\). `synchrony_iff` proves that \(M\) is a forest exactly when every pair fitting \(M\) and every common feasible point of mass \(2w\) have identical row orders on positive support. One implication follows from the preceding arguments.

For the converse take unequal permutations \(p,q\) witnessing forest failure. In the first report every worker places \(p\) first and the other internal option \(q\) next, when distinct. Firms use the reverse order on these options. Outsiders follow in a fixed injective order. The second report switches the internal roles. Each of \(p,q\) is stable in each report by giving one side its first choices. Only the disagreement cells can be marked. The sum of their matrices of weight \(w\) is feasible for both. Some row reverses its two positive partners. In particular this construction shows how synchronization can fail **despite** a common decomposition.

## 4. Finite and integral decomposition

At the root report collect every beginning and ending of a row interval and \(u\) itself in a finite set \(S\). For each positive distinct value take the difference from its predecessor, using zero as the first predecessor. Write \(G\) for the sampled positive values and \(w_t\) for the weights. The proof `sample` proceeds by removing the maximum breakpoint and adding it back, with the invariant

\[
 \sum_{t\in G,\ t\le s}w_t=s \qquad(s\in S).
\]

All weights are positive. This handles mass zero and the empty market as well. For each \(t\) use the simultaneous permutation \(p_t\). Subtracting the two cumulative identities for a given cell gives

\[
 \sum_{t\in G}w_t=u,\qquad
 \sum_{t\in G,\ p_t(i)=j}w_t=x_{ij}.
\]

`decompose` gives such a `Resolution` with all sample locations in the root cut set. Over the integers at mass \(d\ge0\), `integer_decompose` uses the set \(\{1,\ldots,d\}\) with every weight equal to one. Each matching is common and follows the quantile rule in every profile. For a real feasible point of mass one these finite identities are precisely a convex mixture. Conversely common stable permutations remain feasible under mixtures by linearity.

## 5. Separating decomposition from synchronization

The weaker `Expansion` allows arbitrary finitely many common stable permutations with nonnegative weights and the given marginals. It does not impose quantile order. Its finite labels are elements of the ordered ring, allowing any finite list to be indexed. `supported` observes that positive total mass forces some permutation of positive weight. Every one of its cells must be positive in the matrix.

**Two-row converse.** Suppose the mask has two empty worker rows \(a,b\). For each positive \(w\), `mask_iff` states that \(M\) is a forest if and only if every pair fitting it admits an `Expansion` for every common feasible point of mass \(2w\). The forward direction has no spare-row hypothesis. Here is the reverse construction underlying `sharp`.

Choose \(p,q\) witnessing a cycle. Necessarily \(p(a)=q(a)\) and \(p(b)=q(b)\). Fix an active worker \(i\) with \(p(i)\ne q(i)\). Write \(\tau\) for the transposition of \(a,b\). In the two profiles use the following opposing internal options.

| Report | Workers' first choices | Firms' first choices, expressed as a matching |
|---|---|---|
| First | \(p\) | \(q\circ\tau\) |
| Second | \(q\) | \(p\circ\tau\) |

Each agent places its own first partner first, the other internal partner at score two if distinct, and everyone else in a fixed strict order starting at score three, subject to one modification. Insert the designated bridge partner at score one when distinct from both internal partners. The bridges reciprocated at both ends are \(i\) to \(p(a)\) and \(a\) to \(p(i)\). More precisely, every row except \(a\) designates \(p(a)\), while \(a\) designates \(p(i)\). Every column except \(p(a)\) designates \(a\), while \(p(a)\) designates \(i\). Thus a common internal partner remains first, and all lists are strict.

Both permutations in each line of the table are stable in that line. Their weight-\(w\) sums agree across the two lines by `atom_exchange`. The two auxiliary rows and their columns keep fixed lists. In any changed row all non-internal comparisons involving an outsider other than the designated bridge are unchanged at that outsider. The bridge in such a row leads to a fixed column. Hence only the original disagreement cells can be marked, as checked by `mask_bound`.

Suppose a common stable permutation uses only positive cells. There are two cases.

* If \(a\) receives \(p(a)\), worker \(i\) must receive its first option in each report. Otherwise \(i,p(a)\) block since firm \(p(a)\) currently has its lower internal option. The two first options disagree.
* If \(a\) receives \(p(b)\), firm \(p(i)\) must receive its first option in each report. Otherwise \(a,p(i)\) block. In these two reports the firm's first options are the distinct workers \(q^{-1}(p(i))\) and \(i\).

`obstruction` formalizes the cases by inspecting the actual preimage of \(p(i)\) in the proposed permutation. This excludes all common permutations on the support, which suffices to rule out every expansion. We do not require that the fractional point be the only one. We make no general converse for decomposition without the spare rows.

For a concrete example take \(p\) the identity on four labels, \(q\) the transposition of labels zero and one, and use two and three as auxiliary rows. The support consists of two disjoint two-by-two blocks. At \(w=1/2\), the bridge constraints exclude all four choices of internal matchings across the blocks. The known four-by-four obstruction in [Figure 11 of the motivating preprint](https://arxiv.org/pdf/2601.07959#page=38) supplied the pattern. Here a cycle of any length and even multiple cycles can replace the first block while respecting the given mask.

## 6. Cyclic profiles and arbitrary denominators

The small support in the preceding construction raises a separate question. Can a robust intersection force arbitrarily fine fractions at a unique point? We first classify the entire intersection for a class of dense instances.

Take \(n>0\), use residues in \(\mathbb Z/n\mathbb Z\), and let \(p\) permute the row labels. Edge \(ij\) has color \(s=j-p(i)\). Rows prefer smaller colors in their usual representatives \(0,\ldots,n-1\), columns prefer larger ones. The column score is \(n-s\), always between one and \(n\). Every row and every column sees each color once. Addition and subtraction on indices are modular. Prefix lengths, in contrast, are ordinary natural numbers from zero through \(n\).

### A single simplex

Write the following cumulative masses of the first \(k\) colors.

\[
 F_i(k)=\sum_{s<k}x_{i,p(i)+s},
 \qquad H_j(k)=\sum_{s<k}x_{p^{-1}(j-s),j}.
\]

At a cell of color \(s\), the slack is exactly \(F_i(s)-H_j(s)\), because the strictly better column colors are the ones strictly above \(s\). This is `readings`. Every color-constant matrix \(x_{ij}=f(j-p(i))\) with nonnegative \(f\) and \(\sum_s f(s)=u\) is therefore feasible.

Conversely add the all-ones matrix to a feasible \(x\), increasing the mass by \(n\). The new matrix is feasible and strictly positive. Tightness holds everywhere and the added row and column prefixes cancel. At \(j=p(i)+s\), we obtain

\[
 F_i(s)=H_j(s),\qquad F_i(s+1)=H_j(s+1).
\]

The second equality adds the same cell to both sides. This proves `all_bands`, even at zero cells of the original matrix. For \(0<k<n\), use the first equality at color \(k\) in row \(i\) and the second at color \(k-1\) in row \(i'=p^{-1}(p(i)+1)\). Both read column \(p(i)+k\). Hence \(F_i(k)=F_{i'}(k)\). The endpoint prefix lengths are constant by definition and the row totals. Unit translation traverses all row labels. Every prefix is independent of the row, so every single color has row-independent mass. This proves `simplex`. At real mass one the \(n\) color permutations are its vertices.

### Two reports

For relabelings \(p,q\), fix any anchor \(a\) and set

\[
 d_i=(q(a)-p(a))-(q(i)-p(i)).
\]

`common_simplex` shows that a common point is precisely a nonnegative color vector \(f\) for the first profile with total \(u\) and

\[
 f(s)=f(s+d_i) \qquad\text{for every }i,s.
\]

Indeed, the second color vector is forced by the anchor row to be \(g(t)=f(t+q(a)-p(a))\). Substitution gives the displayed condition and its converse. In ordinary group language, the coordinates are constant on cosets of the subgroup generated by the \(d_i\). Lean states the generator identities directly.

A common stable marriage exists exactly when all \(q(i)-p(i)\) are equal. Necessity follows from the period test applied to its zero-one matrix. A nonzero period would give another positive cell in the same row. For sufficiency use \(p\) itself. In the second report all assigned colors agree, so an improvement for a worker cannot also improve the firm's assignment. This is `common_atom`.

For example, with six labels take \(p\) to be the identity and \(q\) to exchange zero and two. An unaffected anchor gives periods zero, two and minus two. The even and odd colors each have a common weight, say \(v,w\). Over the reals the intersection at mass one is exactly the segment \(v,w\ge0,\ 3v+3w=1\). No point on it is a permutation matrix.

### Forcing a prescribed denominator

A single period equal to one forces the color vector to be constant. `force_uniform` gives the exact condition \(x_{ij}=w\) for all cells with \(w\ge0\) and \(nw=u\). Now let \(p\) be the identity and \(q\) exchange zero and one. For \(n\ge3\), row two is an unaffected anchor and row one gives period one, as checked by `adjacent_step`. Thus over the reals there is a unique mass-one point with entries \(1/n\). Over the integers at nonnegative mass \(d\) the intersection is nonempty precisely for multiples of \(n\), by `denominator`. This proves unbounded denominators with just two reports.

The size bound is substantive. At \(n=2\) that transposition is translation by one on both labels, and both color matchings remain stable. Also, permuting two worker labels here changes the induced orders on the **firm side**. This construction makes no claim that just two preference lists change.

## 7. Checks and limits

`scripts/crosscheck.py` tests randomly sampled pairs of size three by directly enumerating stable permutations and checking the second report's inequalities on midpoints. It checks the bridge construction on 867 relabelings across sizes four through eight and compares the permutation definition of forest against a graph traversal on all 512 masks of size three. Finally, direct enumeration through size eight checks the small cyclic stable sets. The bounded experiments supplied no hypotheses to Lean.

The cyclic theorems classify these specific rank lists. They give a lower-bound family for possible denominators, with no claim of a universal upper bound. The mask condition is about worst-case guarantees subject to allowable locations. A cyclic edge set in a particular observed comparison alone entails neither nonintegrality nor failure of common stability. Nothing requires a nonempty intersection in the sufficient direction. For a nonvacuous existence example, identical profiles with all agents assigned their respective first choice yield a common integral point.

Lean checks the statements in the declarations cited above. The graph interpretation, terminology of convex polytopes and illustrative specializations are mathematical readings of those identities. The [metadata](../metadata.json) records the literature-search limits. The exposition is a guide to an Apache-2.0 formalization, without a claim of priority or journal review.
