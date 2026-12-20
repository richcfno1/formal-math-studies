# Simultaneous integer restrictions of a meet tensor

## 1. The finite problem

Use mask weights $1,2,4$ for $a,b,c$. The input lists are $F=(2,6,7)$ and $G=(1,5,7)$, and the output list is $(0,1,2,4,5,6,7)$. In the basis of these seven masks let

$$
T=\sum_{x\in F,\ y\in G} e_x\otimes e_y\otimes e_{x\cap y},
\qquad
Y_{p,q}=\sum_{u=1}^p\sum_{v=1}^q e_u\otimes e_v\otimes e_{uv}.
$$

Intersection means bitwise AND. A restriction sends the three factors through separate integer matrices. With $p,q$ positive, a pair is feasible if the image equals $Y_{p,q}$ coefficient by coefficient. Copies are grouped by site. Thus in a square the first map acts on all nine first-input words. This target is a product of two shared indices in the terminology of [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L591-L617).

A Lean presentation stores three lists indexed by one finite type $E$. A term $e$ contributes the basis tensor labelled by $(r(e),s(e),t(e))$. The definition of extraction is precisely

$$
\sum_{e\in E} A_{r(e),u} B_{s(e),v} C_{t(e),z}
   = \mathbf 1_{(u,v)=z}
$$

for every $u,v,z$. The first index of a matrix is its source. The full target requires all $pq$ pairs. The condition does not permit a separate choice of the first map for each second label.

## 2. An integral normal form

The original table and the resulting incidence matrix are

$$
\begin{pmatrix}
\varnothing&\varnothing&b\\
\varnothing&c&bc\\
a&ac&abc
\end{pmatrix},
\qquad
\begin{pmatrix}
1&0&1\\
0&1&1\\
1&1&1
\end{pmatrix}.
$$

For each output $z$, let $a(z),b(z)$ be the first rows in the two chains containing $z$. Send each output basis vector $e_w$ to the sum of $e_z$ over the listed $z\subseteq w$. Its $z$-slice is now the product of two suffix sums. On each input apply first differences, sending $e_i$ to $e_i-e_{i+1}$ with a zero vector beyond the end. A suffix sum collapses to its first basis vector. This gives

$$
X=\sum_z e_{a(z)}\otimes e_{b(z)}\otimes e_z.
$$

The seven pairs are distinct. The output therefore labels edges individually. The matrices are triangular with unit diagonal. The proof checks the actual inverses and both tensor identities. Evaluating against arbitrary integer covectors shows that local transformations compose. Applying this identity in each variable of a double sum gives the corresponding restriction of squares. This transports both successes and impossibilities to the original intersection table.

## 3. Upper bounds

In edge coordinates write $u_i,v_j$ for the images of the input basis vectors. Each output matrix unit must be an integer linear combination of $u_i\otimes v_j$ over the edges $(i,j)$. A row of degree $d_i$ contributes at most $\min(q,d_i)$ dimensions. Writing $d'_j$ for the column degrees gives

$$
pq\le \sum_i\min(q,d_i),\qquad pq\le\sum_j\min(p,d'_j).
$$

The formal proof factors the identity matrix over the integers. At each row use either the set of incident edges or the second target index as the intermediate set, choosing the smaller. The intermediate space for the full matrix is the disjoint sum of these spaces. The rank of the product cannot exceed the size of that set.

One copy has degrees $2,2,3$ on both sides. Two copies have degrees $4,6,9$ with multiplicities $4,4,1$. For positive dimensions the same bounds imply each dimension is at most three or nine, respectively. The proof checks only the resulting bounded arithmetic. In particular for $(9,5),(8,6),(7,7)$ the products are $45,48,49$, while the first upper bounds are $41,46,47$. Their transposes fail by the second bound. This leaves exactly the downwards closures of the pairs in the README.

## 4. Matching constructions

For one copy take first images $e_1,e_2,e_1+e_2$ and keep the three columns distinct. Each column sees an integral basis. For two copies use one-based word indices $11,12,\ldots,33$ in this explanation. The source code uses zero-based indices. For the six-by-seven construction the two grids below give the images of the nine words on each side. In the left grid $a,b,c,d,e,f$ denote six basis vectors. Each number in the right grid denotes a basis vector in dimension seven.

$$
U=\begin{pmatrix}
a&b&c+d\\
c&d&e\\
b+d&a+e&f
\end{pmatrix},
\qquad
V=\begin{pmatrix}
1&2&3\\
2&1&4\\
5&6&7
\end{pmatrix}.
$$

For each right label use all left vectors adjacent to some word carrying that label. The following subtractions supply the missing basis elements in order.

| Label | How to obtain the missing vectors |
| --- | --- |
| 1 | $b=(b+d)-d$, $c=(c+d)-d$ |
| 2 | $a=(a+e)-e$, $d=(c+d)-c$ |
| 3 | $d=(b+d)-b$, $c=(c+d)-d$, $e=(a+e)-a$ |
| 4 | $b=(b+d)-d$, $a=(a+e)-e$ |
| 5 | $d=(c+d)-c$, $b=(b+d)-d$ |
| 6 | $c=(c+d)-d$, $a=(a+e)-e$ |
| 7 | All are present |

These expansions are the columns of a single output map. Lean stores the nonzero terms as lists of signed edge pairs. The sparse evaluation lemma converts the list calculation to the full sum in the definition. All identities are checked by kernel reduction.

For eight by five take eight standard vectors followed by their sum. The five column classes are $\{11,23\},\{12,31\},\{22,13\},\{21,32\},\{33\}$. Each sees at least eight left words. Any eight vectors generate the integer lattice. For nine by four retain all rows and color columns by whether each letter equals three. Each row sees all four colors. Permuting the output edges exchanges the inputs, and coordinate projections give all smaller positive dimensions. Thus the maximum products are $6$ and $42$.

## 5. Why the first map must mix

Suppose every first-input word maps to a vector with at most one nonzero coordinate. For a fixed first target coordinate $u$, the incident edges of words contributing to $u$ must carry a full $7$-by-$7$ identity after contraction. At least seven such edges are needed by rank. Give the unique left word of degree nine price two and each other word price one. Every degree is at most six times the price. Each target coordinate therefore needs total price at least two. Six coordinates need at least twelve units, but there are only ten. This contradiction does not constrain the second map.

This argument takes place after the basis changes in Section 2. A restriction on the form of the first matrix is basis dependent. The mixing conclusion concerns that edge basis only.

## 6. Interpretation and prior work

In [Mira's equation (2)](https://github.com/Mira-Cult/math/blob/ea28013bc7ee4da8fdaa9318aefcbfe46fc46450/notes/combinatorics/union-closed-families/manuscripts/random-families.md#L24-L30), after taking complements, mix the two chains with equal probability. Each averaged point frequency equals $2/3$, and each diagonal pair has three possible outputs. The criterion for the cross count $K$ becomes

$$
(\log 3+\log K)/2\ge (4/3)\log 3.
$$

A product of independent labels gives a lower bound on the required output dimension, since the output flattening has rank $pq$. Thus one copy certifies six by this test, whereas two copies give $K^2\ge42$. The integer comparisons $6^3<3^5$ and $42^3>3^{10}$ are in the formal statement. Direct counting gives $K=7$ immediately. The issue examined here is the strength of simultaneous label extraction. No general lower bound in terms of point frequencies follows from this calculation.

The spanning formulation belongs to the theory of tensor matroids. In characteristic zero, [Brakensiek et al., Theorem 1.1(3)](https://arxiv.org/pdf/2405.00778#page=3) identifies generic spanning for this square at dimensions six and seven with independence of the missing edges in the $(3,2)$ bipartite rigidity matroid. Apply [Kalai, Nevo and Novik, Lemma 3.7(1)](https://arxiv.org/pdf/1312.0209#page=9) in reverse. Delete columns $13,23,31,32$, of missing degree three. Delete those same rows, now of missing degree two. Three of the four remaining corner columns can be deleted with degree three each. The nonisolated edges form a three-edge star. Remove two leaves and use independence of the final edge. This supplies a prior route over characteristic zero. Generic spanning by itself does not certify an integral right inverse.

The Lean development uses explicit integer maps throughout. Its lower-bound identities also survive reduction into any field, and the elementary rank arguments work over a field. The exported Lean statements are over the integers. The generic matroid implication, the probabilistic interpretation, and any asymptotic or spectral results are outside the formal proof.
