# When do successive graph penalties add exactly?

## Setting and relation to earlier work

Fix a finite vertex type $I$. All measurements and capacities are real. A graph is the entire nonnegative array $G$, with zeros for absent arcs. Loops have no effect. Two opposite arcs of the same weight give the standard weighted absolute difference. With one arc we penalize a violation of an order constraint. We use the same positive vertex masses in all passes.

Write $J_G(x)=\sum_{ij} G_{ij}(x_i-x_j)_+$ and $F_G(y,x)=\frac12\sum_i m_i(x_i-y_i)^2+J_G(x)$. The argmin in $x$ is denoted by $P_G(y)$. A stack is ordered by application, with the first listed layer applied first.

Kirisits, Scherzer and Setterqvist [1, Proposition 5.2(3), (5.3), Theorem 5.4] discuss the relation between the semigroup property and TV flow, including failure on general graphs. Yu [2, Theorem 1] gives a sufficient subgradient inclusion for composing two proximal maps. The graph model, the use of subgradients and the semigroup question have substantial prior history. Chatterjee and Ghoshal [3] give pointwise formulas on graphs and consider asymmetric regularization. Here the target is a test on capacities alone for exact *sequences* of possibly different directed penalties, including an error model. The questions and the tests below are self-posed. Priority remains open.

## 1. A flow representation with an exact residual

Write $0\le q\le G$ entrywise and $D_i(q)=\sum_j(q_{ij}-q_{ji})$. Define the nonnegative residual

$$
R_G(x,q)=J_G(x)-\sum_i x_iD_i(q)
 =\sum_{ij}\big[G_{ij}(x_i-x_j)_+-q_{ij}(x_i-x_j)\big].
$$

The summands are nonnegative. The residual vanishes exactly when $q$ is tight at $x$. For $x_i>x_j$ this means $q_{ij}=G_{ij}$ and $q_{ji}=0$. Equal values impose no extra restriction. A tight flow always exists, for instance by setting all free entries to zero.

For completeness the formalization constructs the proximal map. The compact box admits a maximizer of

$$
D_y(q)=\sum_i y_iD_i(q)-\sum_i D_i(q)^2/(2m_i).
$$

Set $x_i=y_i-D_i(q)/m_i$. On the segment from $q$ toward any feasible $r$, the dual increment at fraction $a$ is

$$
a\langle x,D(r)-D(q)\rangle-a^2\sum_i(D_i(r)-D_i(q))^2/(2m_i).
$$

At the maximum the linear coefficient is nonpositive. Indeed a positive coefficient $b$ would require the quadratic cost coefficient $c$ to be at least $b$ at $a=1$, and $a=b/(2c)$ gives a contradiction. Compare with the tight choice at $x$ to obtain $R_G(x,q)=0$.

Use $S_q(x)_i=x_i+D_i(q)/m_i$. Direct expansion gives

$$
F_G(S_q(x),z)-F_G(S_q(x),x)=
\tfrac12\sum_i m_i(z_i-x_i)^2+R_G(z,q)-R_G(x,q).
$$

A tight pair thus gives the unique minimizer. Conversely if $P_G(S_q(x))=x$, the maximizing flow just constructed has the same divergence as $q$, so $q$ is tight too. In particular every vector is an achievable output, and any tight flow can be used to build a preimage. See `exists_fit`, `minimizing`, `inverse` and `converse`.

## 2. Exact ordered-pair envelope

For distinct $i,j$ and $k$ outside the pair define

$$
b_k=\frac{H_{ik}}{m_i}-\frac{H_{jk}}{m_j},\qquad
a_k=\frac{H_{kj}}{m_j}-\frac{H_{ki}}{m_i}.
$$

Our test uses the signed number

$$
\delta_{ij}(H)=H_{ij}(1/m_i+1/m_j)+\sum_{k\ne i,j}\min(b_k,a_k).
$$

Take $z_i>z_j$ and a tight flow $r$ for $H$ at $z$. The two endpoints contribute the first term to $D_i(r)/m_i-D_j(r)/m_j$. If $z_k<z_i$, the arcs between $i,k$ are fixed and the bounds at $j$ give a contribution at least $b_k$. If $z_k\ge z_i$, the arcs between $k,j$ are fixed and the contribution is at least $a_k$. The bounds include ties. This proves `margin_bound`.

All these terms can be minimized simultaneously for this pair. Choose any $d>0$, put $z_i=d$, $z_j=0$, and put each remaining $z_k$ at $-1$ when $b_k\le a_k$ and $d+1$ otherwise. Every tight flow attains the margin. From $y=S_r(z)$ we get $y_i-y_j=d+\delta_{ij}(H)$. Conversely every positive fitted difference $d$ requires $y_i-y_j\ge d+\delta_{ij}(H)$. Thus

$$
\max_{y_i-y_j=t} (P_H(y)_i-P_H(y)_j)_+
       =(t-\delta_{ij}(H))_+ .
$$

The maximum at zero follows immediately from the upper bound and existence of inputs with the specified difference. The whole construction is `envelope`. For symmetric capacities, $\delta_{ij}$ reduces to the direct edge term minus the sum of absolute differences of normalized off-pair rows. For unit vertex masses and simple undirected edges the test at an edge permits at most two outside vertices adjacent to just one endpoint.

## 3. Why the full suffix matters

Call a pair supported by $G$ if $i\ne j$ and $G_{ij}+G_{ji}>0$. Say $H$ preserves $G$ when the margin of $H$ is nonnegative in both directions of every supported pair. This condition has three equivalent forms.

1. $H$ preserves $G$.
2. Every $G$-tight flow at any $x$ stays tight at $P_H(x)$.
3. $P_{G+H}(y)=P_H(P_G(y))$ for all $y$.

For the first implication, a strict inequality in the output forces the same strict inequality in the input by the envelope. To reverse it, when $\delta_{ij}<0$ use the attaining construction with $d=-\delta_{ij}/2$. This gives a strict crossing, and a tight flow on the supported pair cannot serve both orders.

For the equivalence with joint optimality, note the identities

$$
S_q(S_r(z))=S_{q+r}(z),\qquad
R_{G+H}(z,q+r)=R_G(z,q)+R_H(z,r).
$$

Both terms are nonnegative. At the end of the second pass the second residual is zero, so a joint solution is equivalent to the first flow staying tight. Quantification over all inputs includes every choice of intermediate state and tight first flow by the preimage construction. These are `no_cancel`, `stable_iff` and `pair_iff`.

For a longer stack, the sum of flows of the suffix is feasible for the summed suffix graph. If the whole stack is exact on all inputs, that suffix flow must itself be tight at the terminal vector. Surjectivity of the first pass makes the suffix exact on every input. Conversely an exact suffix is one joint map. Peeling one layer therefore gives the test in `cascade`. At every position compare the current graph with the **sum** of all later graphs. The number of scalar operations for direct evaluation on dense arrays is $O(L|I|^3)$ for $L$ layers by accumulating suffix sums.

## 4. Variable scales and a strict separation

For nonnegative scalars the margin is positively homogeneous and superadditive in the capacity array. The second fact follows termwise from the minimum of two linear functions. Scaling a graph by a positive number preserves support. In particular exact composition of two positive multiples of a fixed graph at one pair of scales is equivalent to exactness for every such pair, with the same margin test. This is `semigroup_iff`.

If every layer can independently have any nonnegative scale, joint exactness for all these choices is equivalent to preservation for each earlier and later pair. Necessity follows by setting the other scales to zero. Conversely superadditivity makes the suffix criterion hold for every scaled sequence. The quantifiers, including zero layers, are implemented by `Vary` and `uniform`.

This stronger criterion can reject an exact fixed stack. With three vertices and unit masses take $A$ to be the unit arc $0\to1$, $B$ the unit arc $0\to2$ and $C$ the array of ones. The ordered margin $\delta_{10}(B)=-1$ rejects $A,B$. But $\delta_{10}(B+C)=1$ and $\delta_{01}(B+C)=2$. The last pass preserves $B$. Thus $A,B,C$ is exact, while unconstrained layerwise rescaling fails. See `Example.masked`.

## 5. Arc intervals and intermediate disturbances

Write $A=[A^-,A^+]$ and $B=[B^-,B^+]$ for independent entrywise capacity intervals of the first and second graphs. Between passes allow $x$ to become $w$, with $|w_i-x_i|\le e_i$. Errors may have either sign, independently. For the ordered test $i,j$, form $H^*$ from $B$ by taking every entry on row $j$ or column $i$ at its upper bound and every other entry at its lower bound. This puts $H_{ij}$ at its lower endpoint and minimizes both $b_k$ and $a_k$ simultaneously for every outside vertex. It therefore minimizes $\delta_{ij}$, including when there are ties or zero lower bounds.

Define

$$
\rho_{ij}=(e_i+e_j-\delta_{ij}(H^*))_+ .
$$

Among all $H\in B$, $x_i\le x_j$ and allowed perturbations $w$, the maximum of $(P_H(w)_i-P_H(w)_j)_+$ equals $\rho_{ij}$. The envelope gives the upper bound. Take an attaining input $w$ for $H^*$ with $w_i-w_j=e_i+e_j$. Moving the two coordinates back by their error limits gives an unperturbed tie. See `Noise.sharp`.

For a tight first flow $q$ at $x$, decompose its terminal residual at $z=P_H(w)$ into directed contributions

$$
L_{ij}=(G_{ij}-q_{ij}+q_{ji})(z_i-z_j)_+,\qquad R_G(z,q)=\sum_{ij}L_{ij}.
$$

The identity follows by adding opposite directions. Each coefficient lies between zero and $G_{ij}+G_{ji}$. If $x_i>x_j$ the coefficient is zero. Otherwise the output gap is bounded by $\rho_{ij}$. For each fixed ordered pair the exact worst contribution is

$$
\max L_{ij}=(A^+_{ij}+A^+_{ji})\rho_{ij}.
$$

Take $G=A^+$, the tied construction just given and a tight first flow with $q_{ij}=0$, $q_{ji}=G_{ji}$. The preimage $S_q(x)$ realizes that flow. Thus the maximization includes actual first-pass optimality and a realizable perturbation. This is `sharp_loss`. The individual contributions can depend on the tight flow, but their sum depends only on its divergence. Summing the individual upper bounds is valid. Their individual extremizers can be different.

For clarity, if the two-pass input is $u=S_q(x)$ and the second flow is $r$, then the joint datum after translating the error to the input is $u+w-x=S_{q+r}(z)$. The primal objective there minus the dual value at $q+r$ is precisely $R_{G+H}(z,q+r)=R_G(z,q)$. This follows by expanding the quadratic as in Section 1. Thus the residual is a primal-dual gap, which also upper bounds primal suboptimality. Vanishing of every worst directed contribution is equivalent to

$$
e_i+e_j\le\delta_{ij}(H^*)\qquad
\text{on both orientations of the upper support of } A.
$$

For a zero-width error box this gives the two-graph interval criterion. See `secure_iff` and `Band.robust_pair`.

## 6. Exact uncertain stacks

Pass $\ell$ picks a graph $G^\ell$ from its box and a bias $b^\ell$ with $|b_i^\ell|\le e_i^\ell$. Starting with $x^0=y$, set

$$
x^\ell=P_{G^\ell}(x^{\ell-1}+b^\ell).
$$

The universal property asks for

$$
x^L=P_{\sum_{\ell=1}^L G^\ell}\left(y+\sum_{\ell=1}^L b^\ell\right)
$$

for every datum and every allowed realization. The comparison keeps the same realized perturbations. It does not assert immunity of the estimate to changes in the data.

For a fixed realization, summing all input-output equations telescopes. Thus the last vector is paired with the sum of the flows at the translated datum. Exactness requires each constituent residual to vanish at this vector. As before the tail must be exact by surjectivity. To recover an arbitrary intermediate $x$ with first flow $q$, choose the initial datum $S_q(x)-b^1$. This gives `recursion`. For an exact tail the only remaining condition is that each first flow remain tight after the tail's joint map with its summed bias.

Summing independent closed boxes gives exactly the box of summed endpoints. In one coordinate, given $a+c\le s\le b+d$, take $u=\max(a,s-d)$, $v=s-u$. Then $u\in[a,b]$ and $v\in[c,d]$. Applying this independently to capacities and biases and inducting proves that every admissible tail total has an actual realization (`sums`). For each layer form $A$ from that layer, $B$ by summing all later capacity boxes and $e$ by summing all later bias bounds. Section 5 now gives the equivalence in `reduction` and hence `uncertain`. The empty tail gives zero widths and zero capacities. All its tests are automatic. Failure means a strict objective gap for some datum and realization (`failure`).

## 7. Checks, scope and sources

The two scripts use a different three-vertex solver. It enumerates all weak orders of the fitted coordinates. Within each order the penalty is linear in the block levels, so each level is the mass-weighted mean corrected by the interblock capacities. Retain the ordered candidates and minimize the true objective over them. Every minimizer is stationary on the relative interior of its own ordered partition, so this covers ties. All calculations use exact rational arithmetic.

* `check.py` tests 1,000 pairs. There are 458 predicted compatible cases with agreement on sampled inputs and 542 failures with explicit crossing inputs.
* `stacks.py` tests 900 sequences of two to five passes with interval capacities and errors. For 301 passing instances it checks a sampled realization. For each of 599 failed instances it selects the last failing position, gives the suffix its hostile capacities, realizes a crossing and works backward through the earlier passes. The independent solver confirms disagreement and recovers the specified terminal vector.

These finite checks complement the universally quantified Lean statements. The algebraic tests concern a common diagonal mass metric and scalar data. Correlations between errors and capacities can prevent the simultaneous endpoint choices in Section 5. Learning the graph from the instance, optimization over permutations and best joint residual constants are separate problems.

The [independent checker record](../verification/nanoda.json) contains the targets, tool hashes, output and configuration. Export the listed declarations with `leanexport Main -- <targets>` from the compiled modules. In an external build directory write that output to `proof.ndjson` and invoke `nanoda_bin` on the recorded configuration.

1. C. Kirisits, O. Scherzer and E. Setterqvist, [Invariant φ-Minimal Sets and Total Variation Denoising on Graphs](https://www.csc.univie.ac.at/paper/KirSchSet19a.pdf#page=16), SIAM Journal on Imaging Sciences 12 (2019), 1643–1668.
2. Y.-L. Yu, [On Decomposing the Proximal Map](https://papers.nips.cc/paper/4863-on-decomposing-the-proximal-map.pdf#page=3), NeurIPS (2013).
3. S. Chatterjee and D. Ghoshal, [Pointwise Minmax Representations for Total Variation Denoising on Graphs](https://arxiv.org/abs/2611.25287), arXiv preprint.
