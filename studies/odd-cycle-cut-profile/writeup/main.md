# Distance from bipartiteness above the three-eighths degree threshold

Technical notes for the [Lean source](../lean/Main.lean) under the repository's Apache-2.0 license.

## 1. Question and results

How close to bipartite can a triangle-free graph be if its minimum degree is large and it still has an odd cycle? For an ordinary graph of this kind on $n$ vertices with minimum degree $D>3n/8$, we prove that **at least $(3D-n)^2$ edges must be deleted**. For every integer pair $3n<8D$, $5D\le 2n$, $n>0$, there is a graph attaining this bound with minimum degree exactly $D$.

To ask which *intermediate* costs occur, allow positive real masses on vertices, also called atoms. How small a weighted graph can realize a prescribed minimum degree and deletion cost? Does allowing edges of fractional capacity change the answer? We pose these joint questions here. Their motivation is the combination of two classical lines of work.

* [Häggkvist (1982), p. 89, abstract](https://doi.org/10.1016/S0304-0208(08)73552-7) states that “every triangle-free graph with minimum degree more than $\frac{3n}{8}$ is homomorphic with a 5-cycle.” [Wang, Yang and Zhao (2024), Theorems 1.2 and 1.3](https://arxiv.org/pdf/2408.05547v1#page=2) give the classical $2n/5$ and $3n/8$ thresholds and examples showing their sharpness. Our Lean development includes a direct weighted structural proof.
* [Balogh, Clemen and Lidický (2021), Conjecture 1 and Theorem 2(b)](https://arxiv.org/pdf/2103.14179v1) discuss the Erdős upper bound $D_2(G)\le n^2/25$ for the number of edges to be deleted. Their theorem covers sufficiently large ordinary graphs of edge density at least $0.3197$, which includes the degree range here. Our questions include a lower bound, stability, an inverse problem and minimal finite realizations. The restriction on minimum degree is essential to the proof. We make no claim about unrestricted triangle-free graphs.

Related work also treats homomorphic preimages and weighted graphs. [Heinig (2009), Conjecture 6](https://arxiv.org/pdf/0907.3928v3#page=7) proposes an upper bound for homomorphic preimages of Andrásfai graphs, which include the five-cycle as a target. A [December 2026 project note](https://itsdavis.com/solved-conjectures/results/erdos-23-vega/three-colours/) reports a product-weighted upper bound for three-colorable triangle-free graphs and explicitly limits its formalization claim. [Cui Xinghui (December 2026), abstract](https://certxiv.org/abs/certxiv:2612.00112v5) reports an independent Lean formalization of the exact deletion count for balanced integral five-cycle blow-ups. The [Formal Conjectures statement `Erdos23.blowupC5_tight`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/23.lean#L107) also links to a [Lean proof of the lower bound in this balanced special case](https://github.com/YuguangTong/formal-conjectures-proofs/blob/c6e4b131d584b2ea3cf4d2a8510c80ccc1cbacda/FormalConjecturesProofs/Erdos23/SmallCases.lean#L96). This is the instance $n=5k$, $D=2k$ of the integer construction here. None of these external proofs or computations is used here.

### Formal domain

Let $V$ be a finite type with $w_x>0$ and $\sum_x w_x=1$. A symmetric matrix $A$ has entries in $[0,1]$. Its support consists of pairs with $A_{xy}>0$. Require the support to be triangle-free and nonbipartite. The triangle prohibition includes repetitions and therefore excludes loops. The degree and cost are

$$
d_x=\sum_y w_y A_{xy},\qquad
\ell(b)=\frac12\sum_{x,y}w_x w_y A_{xy}\mathbf1_{b(x)=b(y)},\qquad
r=\min_{b:V\to\{0,1\}}\ell(b).
$$

The minimum exists by finiteness. Equivalently $r$ is the least total capacity removed to leave bipartite support. Any retained kernel $0\le B\le A$ with bipartite support has a proper two-coloring, so every monochromatic pair of that coloring loses all of its capacity. Conversely, deleting exactly the monochromatic pairs of an optimal coloring works. In particular partial deletion of edges cannot help. See [Deletion](../lean/Deletion.lean).

Write $d=\min_x d_x$ unless we explicitly call it a lower bound. In Lean, `Dense` includes the lower bound, while `Fixed` also requires a vertex attaining it and the exact value of $r$. Binary instances have $A_{xy}\in\{0,1\}$ and still permit arbitrary positive vertex masses. Atom count means $|V|$ before any merging of twins.

### Exact joint range and two transitions

For $d>3/8$, put

$$
L=3d-1,\quad U=1-2d,\quad
B=\frac{d(1-d)}6,\quad
q_*=\sqrt{d^2+d/2}-d,\quad C=q_*^2.
$$

[OddCut.spectrum](../lean/Spectrum.lean) gives the exact region

$$
d\le 2/5,\qquad L^2\le r\le 1/25,\qquad
r=1/25\ \Longrightarrow\ d=2/5.
$$

If $d$ is only a lower bound, drop the last implication. Every point of the exact region has a binary realization. [OddCut.profile](../lean/Main.lean) determines both minima below, with [strict separation](../lean/WeightedAtoms.lean) $L^2<B<C<1/25$ whenever $3/8<d<2/5$.

| Cost | Minimum atoms with capacities in $[0,1]$ | Minimum atoms with binary capacities |
| --- | ---: | ---: |
| $L^2\le r\le B$ | 5 | 5 |
| $B<r\le C$ | 5 | 7 |
| $C<r<1/25$ | 6 | 7 |

At $d=2/5$ all four cost levels coincide, and five atoms suffice in both models. Even the thin middle interval is real. For example $d=19/50$ and $q=991/5000$ satisfy $q^2>B$ and $2q^2+4dq<d$. Thus $r=q^2$ needs seven binary atoms but only five atoms with fractional capacities.

### Rigidity and stability

There is a partition into five nonempty classes indexed cyclically with edges possible only between consecutive classes. Write $m_i$ for class masses, $J_i$ for the actual total edge mass between $i$ and $i+1$, and $H=\sum_i(m_i m_{i+1}-J_i)$. All joins count edges once. A *complete* realization has unit capacities on every such pair. Equivalently $H=0$, by strict positivity of vertex masses.

In this partition, [OddCut.endpoints and OddCut.stability](../lean/Distance.lean) give the following results. After a cyclic shift put $u=(L,L,U,U,U)$ and $v=(1/5,\ldots,1/5)$.

* Equality $r=L^2$ holds precisely for complete realizations with masses $u$, up to the shift. Equality $r=1/25$ holds precisely for complete realizations with masses $v$.
* One partition and choice of shift satisfy all four estimates

$$
\begin{aligned}
L\|m-u\|_1&\le 8(r-L^2),&
LH&\le 4U(r-L^2),\\
\|m-v\|_1&\le 150(1/25-r),&
4H&\le 25(1/25-r).
\end{aligned}
$$

These statements allow $d$ to be a lower bound. No optimality is asserted for the four stability constants. Further rigidity at $B$ and $C$ appears in Sections 5 and 6.

## 2. Structural reduction

The argument in [Completion](../lean/Completion.lean), [Patterns](../lean/Patterns.lean) and [Structure](../lean/Structure.lean) works with the support. Its neighborhood masses dominate the weighted degrees. Enlarge the support to an inclusion-maximal triangle-free relation. This preserves the minimum mass condition and nonbipartiteness. Every two distinct nonadjacent vertices now have a common neighbor.

Choose a vertex $r_0$. Some edge $xy$ lies outside its neighborhood, since that neighborhood is independent and its complement cannot also be independent. Common neighbors of the pairs $r_0,x$ and $r_0,y$ give a five-cycle $c_0,\ldots,c_4$. Triangle-freeness rules out chords.

A vertex meets at most two frame positions. A vertex meeting two has a label $i$ when it meets $c_{i-1},c_{i+1}$. The remaining vertices are called sparse. Counting the five neighborhood masses shows that sparse mass is at most $2-5d$. Meanwhile every nonedge between distinct vertices has common neighborhood mass at least $3d-1$. Indeed both neighborhoods avoid the neighborhood of a common neighbor, so their union has mass at most $1-d$. Since $3d-1>2-5d$, some common neighbor has a label.

Adjacent labeled vertices have adjacent labels, since otherwise they would share a frame neighbor. In fact each vertex $x$ of label $i$ has precisely the neighbors of $c_i$ in the enlarged support.

1. If $y$ meets $c_i$ but misses $x$, take a labeled common neighbor $z$ of $x,y$. Its label is adjacent to $i$, so $z$ meets $c_i$, making a triangle.
2. If $y$ meets $x$ but misses $c_i$, take a labeled common neighbor $z$ of $c_i,y$. Its label $k$ is adjacent to $i$. As $x$ meets $c_k$, the first step implies that $x$ meets $z$, again impossible.

Each label class avoids both neighborhoods of the opposite edge $c_{i+2}c_{i-2}$, so its mass is at most $1-2d$. A sparse vertex can meet at most one label class. Its degree in the enlarged support would be at most $(2-5d)+(1-2d)<d$. Thus all vertices have labels and the frame hits every label. Restricting back to the original kernel gives the asserted partition. The added edges have played no role in cut costs.

## 3. Why splitting classes cannot evade the lower bound

### A pitfall

It would be tempting to optimize only over cuts that keep every class intact. Here is a diagnostic example, separate from the Lean proofs. Start with a balanced complete pentagon. Split class 0 into two atoms of mass $1/10$. For one atom reduce capacity toward class 1 to $p$, and for the other do the same toward class 4, where $7/8<p<1$. The minimum degree is $(1+p)/5>3/8$. The best whole-class cut costs $(1+p)/50$, the smaller of the five joins. Alternating colors on classes 1 through 4 lets each atom in class 0 agree only with its weaker neighbor. This costs just $p/25$. It is optimal because any monochromatic edge on the four-class path alone costs $1/25$, and in the alternating case each split atom pays at least $p/50$. The regression script checks this effect for 24 rational parameters.

### Local inequalities

For a fixed partition, set $s_i=m_{i-1}+m_{i+1}-d$. These quantities are nonnegative, and every vertex in class $i$ is missing at most $s_i$ mass from its two possible neighboring classes. On two consecutive classes write $a=m_i$, $b=m_{i+1}$, $s=s_i$, $t=s_{i+1}$. The five degree inequalities and total mass one give

$$
L+s+t\le \min(a,b),\qquad m_j\le U\quad\text{for all }j.
$$

For example $a-L-s-t=1-d-m_{i-1}-m_{i+1}-m_{i+2}=s_{i-1}$. These estimates imply $5d\le2$. See [Model](../lean/Model.lean).

For an arbitrary coloring, let $x,y$ denote the masses of a chosen color in these classes and $E$ the monochromatic mass of the join. The rectangle estimates of [Links](../lean/Links.lean) and [Cuts](../lean/Cuts.lean) give

$$
\begin{aligned}
E&\ge x(y-s)+(a-x)(b-y-s),\\
E&\ge y(x-t)+(b-y)(a-x-t),\\
E&\ge x(y-s)+(b-y)(a-x-t).
\end{aligned}
$$

The last bound uses opposite orientations for the two colors. The fourth inequality exchanges the endpoints. Summing the first two and using $as+bt\le\max(a,b)(\min(a,b)-L)$ gives

$$
2E\ge L\max(a,b)+(a-2x)(b-2y).
$$

[Scalar](../lean/Scalar.lean) proves two consequences.

* If $2x\le a$, then $E\ge Lx$. For $2y\le b$ use the product bound above. Otherwise put $z=b-y$. In the mixed bound subtract $Lx$. For $x\le z$, the result is at least $(z-x)(L+s)+x(y-z)$. For $z\le x$ it is at least $(x-z)t+z(a-2x)$. Both are nonnegative.
* If $2x\le a$ and $2y\le b$, then
  $2(E+Lx+Ly)\ge L^2+L\max(a,b)$.
  Indeed $(a-2x)(b-2y)+2L(x+y)\ge L^2$. If $2(x+y)\ge L$ the additive term suffices. Otherwise replace $a,b$ in the product by $L$.

Choose a minority color in each class, breaking ties arbitrarily. Some adjacent pair has the same minority color. Apply the second estimate there and the first estimate on each flanking join. This accounts for three distinct joins. Thus every coloring satisfies

$$
2\ell(b)\ge L^2+L\max(m_i,m_{i+1})\ge 2L^2.
$$

Only the selected pair depends on the coloring. The argument works even with incomplete joins. A second use of the same inequalities with $s=t=0$ shows that a complete subgraph on five classes, with at least $q$ mass in each, already forces cost at least $q^2$ [inside the ambient graph](../lean/Core.lean).

## 4. Stability at both ends

### Near the minimum

Write $\eta=r-L^2$ and take the adjacent pair from an optimal coloring in Section 3. Adding its two inequalities gives $L(m_i+m_{i+1}-2L)\le 4\eta$. The $\ell^1$ distance to the template with $L$ on that pair is twice $m_i+m_{i+1}-2L$, since all other entries are at most $U$. This proves the first lower stability bound.

For each join its missing mass is at most $U$ times the slack at either endpoint. The identity

$$
m_i+m_{i+1}-2L=2s_i+2s_{i+1}+s_{i-1}+s_{i+2}
$$

pays for every join. For the five joins starting at $i,i+1,i+2,i-2,i-1$, respectively, charge the slacks $s_i,s_{i+1},s_{i+2},s_{i-1},s_i$. This yields $H\le U(m_i+m_{i+1}-2L)$, proving the second bound. [Holes](../lean/Holes.lean) and [LowerStability](../lean/LowerStability.lean) establish both estimates even for a given nonoptimal coloring, using its excess cost.

At equality all missing mass vanishes, and the selected classes have masses $L,L$. Conversely the complete template admits a coloring whose only monochromatic join is that pair.

### Near the maximum

For any chosen join, alternate colors along the path formed by removing that join from the pentagon. Since the path has four edges, only the chosen join can contribute to the loss. Hence $r\le J_i$ for each $i$. With $h_i=m_i m_{i+1}-J_i$ and $p_i=m_i+m_{i+1}$ we have

$$
4(r+h_i)\le p_i^2,\qquad \sum_i p_i=2.
$$

Some $p_i\le 2/5$, giving $r\le 1/25$. Put $\epsilon=1/25-r$. In the case $p_i\le 2/5$, use $p_i^2\le 2p_i/5$ to obtain $p_i\ge 2/5-10\epsilon$, which also holds in the other case. The complement of any class is the union of two disjoint adjacent pairs, giving $m_i\le 1/5+20\epsilon$. Subtracting this bound for a neighbor from the lower bound on $p_i$ gives $m_i\ge 1/5-30\epsilon$.

Since $m_i\le U\le 1/4$, all $p_i$ lie between $2/5-10\epsilon$ and $1/2$. Bound $p_i^2$ from above by the secant on that interval to get

$$
4h_i\le 5\epsilon+(9/10-10\epsilon)(p_i-2/5).
$$

The last terms sum to zero. This proves the [upper stability estimates](../lean/UpperStability.lean). Equality requires the complete balanced template. Its actual minimum degree is $2/5$, and the lower bound at that degree proves the converse.

## 5. Binary realizations and a gap in atom counts

Every vertex has a positive edge to each of its two neighboring classes. Otherwise its degree would be at most $U<d$. Therefore a missing edge between consecutive classes forces both those classes to have at least two vertices. In a [binary instance with at most six vertices](../lean/Small.lean), every allowed edge is present.

For a complete instance we have the exact formula

$$
r=\min_i m_i m_{i+1}.
$$

For a proof take independent representatives of the classes according to normalized vertex masses. If the fraction of red in class $i$ is $p_i$, the probability of equal colors on a join is $p_i p_{i+1}+(1-p_i)(1-p_{i+1})$. The sum of these probabilities is at least one, as every transversal gives a two-coloring of an odd cycle. Multiplying by the least adjacent product gives the lower bound on the loss. The corresponding whole-class coloring proves equality. [Rounding](../lean/Rounding.lean) proves the probability inequality algebraically.

Choose a class with degree exactly $d$. In cyclic order write the masses as $a,p,b,c,t$, with $p+t=d$. All consecutive products are at least $r$. The following identity is the [certificate for the binary threshold](../lean/Cap.lean).

$$
\begin{aligned}
d\bigl(d(1-d)-6r\bigr)
&=d\bigl((ap-r)+(at-r)\bigr)\\
&\quad+4\bigl(t(pb-r)+p(tc-r)\bigr)+(p-t)^2(b+c).
\end{aligned}
$$

Every term on the right is nonnegative, so $r\le B$. Equality forces $p=t=d/2$ and $a=b=c=(1-d)/3$. This proves the rigidity statement for binary realizations on at most six atoms.

To realize the entire interval $[L^2,B]$ use a complete pentagon on the five masses

$$
(L+4u/3,\ L+u,\ U-2u/3,\ U-2u/3,\ U-u),
\qquad 0\le u\le 1-5d/2.
$$

The first atom has degree $d$, all other degrees are at least $d$, and the least adjacent product is that of the first two masses. Indeed the third mass dominates the first and the fifth dominates the second. The first product varies continuously between the two desired endpoints. [Segment](../lean/Segment.lean) gives the details.

### A seven-atom construction for the whole interior

For $L^2<r<1/25$ set $q=\sqrt r$ and

$$
z=(1-2q)/3,\qquad e=\min(z-q,q+z-d).
$$

Then $q>L$, $q<1/5$, $d<2z$, $d>z$, and $e>0$. Start with class masses $(q,q,z,z,z)$ and use [these seven atoms](../lean/Interior.lean), indexed from zero.

| Atom | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Class | 0 | 1 | 2 | 3 | 4 | 2 | 3 |
| Mass | $q$ | $q$ | $d-z$ | $z-e$ | $z$ | $2z-d$ | $e$ |

Use every allowed edge except $5$–$6$. Atom 6 has degree $d$ and atom 5 has degree $q+z-e\ge d$. All other atoms have their full class degrees. Removing atom 6 leaves a complete subgraph with at least $q$ mass per class, forcing cost at least $q^2$. The join from class 0 to class 1 witnesses equality. Thus even above $B$ seven atoms always suffice, and there is no parameter pair for which precisely six binary atoms are needed.

## 6. Real capacities and rigidity at the second threshold

If there are only five atoms each class is a singleton. Choose the atom of degree $d$, of mass $a$. Write the other four masses along the remaining path as $b,c,f,g$, and put $q=\sqrt r$. The incident joins sum to $ad$ and each has mass at least $r$, while $bc,fg\ge r$. Consequently $a\le 1-4q$ and

$$
2r\le ad\le d(1-4q).
$$

This is equivalent to $r\le C$. In [CapacityBoundary](../lean/CapacityBoundary.lean) there is a stronger inequality for the two incident join masses $J_-,J_+$.

$$
d\sum_{y\in(b,c,f,g)}(y-q)^2+(J_--r)+(J_+-r)\le d-2r-4dq.
$$

The four positions are counted with multiplicities. For instance
$(b-q)^2+(c-q)^2\le(b+c)(b+c-2q)\le b+c-2q$.
Add its counterpart for $f,g$ and use $J_-+J_+=ad$. At equality in the threshold condition, all four masses are $q_*$ and both incident joins have mass $r$. All other joins have available mass exactly $r$ so they are full. This determines every entry up to cyclic labeling and reversal.

Conversely, in $B<r\le C$ take masses $(1-4q,q,q,q,q)$, scale the two joins at the first atom by $p=d/(2q)$, and keep the other three full. Here $d^2\le 4B<4r$, hence $0<p<1$. The threshold condition is precisely $(1-4q)p\ge q$. All weighted joins have mass at least $r$, and the minimum degree is $d$ at the first atom. Every coloring has a monochromatic join and one can isolate a full join of mass $r$. This gives [five atoms](../lean/WeightedFive.lean) up to and including $C$.

For the remaining interval use $z,e$ from Section 5. Split class 3 into atoms of masses $z-e$ and $e$, preserving all other classes. Give the last atom both allowed edges at capacity $d/(2z)$ and keep all other allowed edges full. The last degree is $d$, and all other degrees are at least $q+z-e\ge d$. Again the complete subgraph that omits the last atom and the join between the two classes of mass $q$ give matching bounds. [WeightedSix](../lean/WeightedSix.lean) formalizes this construction.

For strict separation of the transitions observe that $6(B-L^2)=(2-5d)(11d-3)$ and

$$
(d-2B)^2-16d^2 B=\frac{d^2(2-5d)^2}{9}.
$$

For $3/8<d<2/5$ the first difference is positive and $d-2B>0$, so $2B+4d\sqrt B<d$. At $q=1/5$ the polynomial $2q^2+4dq-d$ is positive. Its positive root $q_*$ is therefore strictly between $\sqrt B$ and $1/5$.

## 7. Integer sharpness and scope of the proofs

[Unweighted](../lean/Unweighted.lean) uses the actual cardinality of a neighborhood and counts ordered monochromatic edges. For a simple relation $R$ on $n>0$ vertices, set $w_x=1/n$ and $A_{xy}=\mathbf1_{R(x,y)}$. Then $d_x=\deg_R(x)/n$ and $\ell(b)=M_R(b)/(2n^2)$ where $M_R(b)$ counts both orientations. In particular `simple_bounds` gives, for integer minimum degree at least $D>3n/8$,

$$
5D\le 2n,\qquad
\forall b,\quad 2(3D-n)^2\le M_R(b),\qquad
\exists b,\quad 25M_R(b)\le 2n^2.
$$

[Integral](../lean/Integral.lean) builds the sharp example for every admissible pair. Its vertex type is the disjoint union of five finite sets of orders

$$
3D-n,\quad 3D-n,\quad n-2D,\quad n-2D,\quad n-2D.
$$

Join consecutive classes completely. The strict lower degree hypothesis and $5D\le2n$ imply both sizes are positive. The natural-number subtractions in the construction and estimates agree with ordinary integer subtraction on this domain. `simple_sharp` proves that the type has cardinality $n$, the relation is triangle-free and nonbipartite, the degree lower bound is attained and a coloring achieves the lower bound on $M_R$. For instance $n=13$, $D=5$ produces classes $(2,2,3,3,3)$ and costs four edges. For $n=5$, $D=2$ it recovers the pentagon and cost one. At a prescribed integer order, no claim is made about filling a continuous interval of costs.

### Formalization boundaries and checks

* Every size claim ranges over finite vertex types. The existence and minimality theorems use `Fin n`. The bounds on more general types use `Fintype`. Arbitrary real vertex masses are supported. The study makes no assertion for non-atomic spaces.
* The support can be incomplete. Neither the structural reduction nor the majority estimates require that a class be a twin class in the original graph. The distinguished binary and fractional examples enforce nonbipartiteness by a strictly positive lower bound for every coloring.
* The atom-size profile uses *attained* minimum degree. Replacing equality with a lower bound would allow the balanced template at $r=1/25$ for every $3/8<d\le2/5$. `lower_degree_spectrum` formally records that different range. The strict threshold $d>3/8$ is kept throughout the general classification.
* [Audit](../lean/Audit.lean) prints the core definitions and main theorem types and checks the axiom dependencies of every named theorem. The independent [regression script](../scripts/check.py) uses exact integer and rational arithmetic. It is outside the proof dependency chain.

The literature check on 2026-12-26 covered the local study metadata and active worktree topics, the cited sources, web and arXiv searches for bipartization bounds, high-minimum-degree triangle-free graphs, weighted realizations and stability of five-cycle blow-ups. Queries targeting Google Scholar, zbMATH, MathSciNet, Erdős Problems, OEIS and formal-conjecture repositories have limited coverage. No prior solution of the joint profile and minimum-size questions was found. The classical structural result and ordinary dense upper estimate have independent precedents as described in Section 1. Priority of the remaining results has not been externally established.
