# Two colors on the generalized triangle

> Technical note for the Lean formalization. The main statement is [`ColoredF5.sharp`](../lean/Extremal.lean). This study has not undergone journal peer review.

**Result.** We give a formal proof of the known failure of Wang, Wang and Yang’s bound for families of triples avoiding a generalized triangle with exactly two colors. The counterexamples are full stars repeated in every color. We determine the exact maximum and classify equality for two colors at every order, and for any number of colors up to six vertices. At higher orders a quantitative inequality bounds the number of repeated triples for each pair of colors.

## 1   The conjecture and the obstruction

Write $abc$ for the triple $\{a,b,c\}$. A copy of $F_5$ consists of $abc,abd,cdx$ on five distinct vertices. Let $H_1,\ldots,H_p$ be triple systems on a common $n$-set, $p\geq 2$. Choose one available color for each edge of any copy. The family is admissible if no choice uses exactly two colors. Conjecture 23 of [1] predicts

$$\sum_i |H_i|\leq\max\left\{\binom{n}{3},\ p\left\lfloor\frac{n}{3}\right\rfloor\left\lfloor\frac{n+1}{3}\right\rfloor\left\lfloor\frac{n+2}{3}\right\rfloor\right\}.\qquad (1)$$

Take every $H_i$ to consist of all triples through the same vertex. No vertex belongs to all three edges of $F_5$. Thus this family is admissible with total $p\binom{n-1}{2}$, exceeding (1) whenever $4\leq n\leq 9$ and $3p>n$.

| Order | Colors | Bound (1) | Star total |
|---|---|---|---|
| 5 | 2 | 10 | 12 |
| 6 | 3 | 24 | 30 |
| 8 | 3 | 56 | 63 |
| 9 | 4 | 108 | 112 |

## 2   Sharp results and reduction to weights

**Theorem 1.** For two colors the following table holds at every order. For any $p\geq2$ it holds at orders at most six. The listed families give all equality cases, allowing permutations of vertices and colors.

| Order | Maximum | Extremizers |
|---|---|---|
| $n\leq4$ | $p\binom{n}{3}$ | Complete in every color |
| $n=5$ | $6p$ | Same star in every color |
| $n=6$ | $10p$ | Same star, or one color if $p=2$ |
| $n\geq7,\ p=2$ | $\binom{n}{3}$ | One color |

The one-color case has a complete triple system in one color with all other families empty. Each displayed construction is admissible. For $n\leq4$ there is no copy, giving the first row immediately.

**Theorem 2.** For $n\geq7$ and any two distinct colors $i,j$,

$$17\left(|H_i|+|H_j|\right)+|H_i\cap H_j|\leq17\binom{n}{3}.\qquad (2)$$

Restrict to these two colors. Give each triple $E$ weight $w(E)$ equal to the number of the two systems containing it. On each $F_5$ the weights must include a zero or all be one. Indeed, if all are positive and one edge has both colors, we may choose colors so that two occur. Hence the weight sum on any copy is at most four, and equals three if all edges are present.

Write $M(S)$ for the sum of weights on a set of vertices $S$, and $D(S)$ for the number of triples there with weight two. If $D(S)=0$, then $M(S)\leq\binom{|S|}{3}$, with equality only when every weight is one.

## 3   The five- and six-vertex sections

Suppose $E=\{a,b,c\}$ has weight two. Write $U=S\setminus E$. In row $x\in E$ define

$$g_x(u)=w((E\setminus\{x\})\cup\{u\}),\qquad h_x(uv)=w(\{x,u,v\})$$

for $u,v\in U$ distinct. Any positive $g_x(u)$ excludes $h_x(uv)$, since these two triples together with $E$ form an $F_5$. For each $uv$, at most one row has positive $h_x(uv)$, by taking $E$ as the third edge of the copy.

**Five vertices.** Put $U=\{d,e\}$. If any $h$ is positive its row contributes at most two, while each other row contributes at most four. Including $E$ gives twelve, with equality forcing the doubled star through that row’s vertex. Otherwise the six $g$ entries split into two copies of $F_5$,

$$\{bcd,acd,abe\},\qquad\{bce,ace,abd\}.$$

Each contributes at most four by the weight rule. The total is then at most ten.

**Six vertices.** For $U=\{d,e,f\}$, index each $h$ entry by the vertex omitted from $U$. The conflicts within one row have the following form.

Two positive $g$ entries exclude the entire $h$ row. The same holds with the roles reversed.

## 4   Rigidity at six vertices

Each row contributes at most six. Indeed, if both types are present there is at most one entry of each type, of total at most four. A row of weight six therefore has all three entries of one type doubled, and the other three absent.

Let $T=w(U)$. If $T>0$, then any two $g$ entries of one row sum to at most two, since they form an $F_5$ with $U$. Thus a row of weight above four must have all three $h$ entries positive. There can be only one such row. We obtain

$$M(S)\leq2+2+6+4+4=18.$$

If $T=0$, the bound is $2+3\cdot6=20$. Equality forces three pure rows and at most one row of type $h$. If all three have type $g$, the triples $bcd,acd,abe$ give a forbidden doubled copy. Thus exactly one row has type $h$, and the system is the doubled star with center the corresponding vertex.

Together with the case $D(S)=0$, this proves the six-vertex inequality. Its only weight patterns at equality are a doubled star and the constant one.

## 5   Seven vertices and beyond

Deleting one vertex at a time from an $n$-set counts each triple exactly $n-3$ times. Thus

$$\sum_{v\in S}M(S\setminus\{v\})=(n-3)M(S).\qquad (3)$$

The same formula holds for $D$ and for the number of triples. At seven vertices (3) gives $M(S)\leq35$, and equality requires all six-vertex sections to attain twenty.

Suppose equality holds at seven vertices and some triple is doubled. Every other triple lies with this one in a six-vertex section. That section must be a doubled star. All weights are therefore even, contradicting $M(S)=35$.

If $M(S)\leq34$, then $2D(S)\leq M(S)$ gives $D(S)\leq17$. Consequently

$$17M(S)+D(S)\leq17\binom{|S|}{3}$$

holds in both cases. Sum this inequality over all one-vertex deletions and apply (3) to induct on $|S|$. This proves (2) and excludes repeated edges at equality in the ordinary two-color bound.

## 6   Recovering the colors

When every weight is one, two triples sharing a pair have the same color. Indeed, a fifth vertex completes them to an $F_5$ and all three triples are present. Any two triples are joined by a sequence of single-vertex exchanges, so all have the same color.

It remains to treat $p>2$ at orders five and six. Write $r=\binom{n-1}{2}$. Every pair satisfies $|H_i|+|H_j|\leq2r$. Summing over pairs gives $\sum_i|H_i|\leq pr$. At equality all pair sums coincide. Comparing pairs with a common index shows every class has size $r$. This rules out the one-color pattern at order six. Every pair consists of the same full star, proving Theorem 1.

The same averaging at $n\geq7$ gives a strict bound $\sum_i|H_i|<p\binom{n}{3}/2$ when $p>2$. Equality would again force equal sizes, whereas every pair would have only one nonempty class.

## 7   Checking the statement and proof

**Scope.** The journal conjecture [1, p. 22] and its preprint version state no order threshold. The adjacent matching conjecture has a separate hypothesis. The full star already appears in [1] for the uncolored problem. Repeating it in every color contradicts (1) even when there are enough vertices for a copy of $F_5$.

The balanced tripartite product in (1) is the uncolored extremal number for $n\geq33$ by [2]. Our counterexamples stop below that range. The proposed bound for three or more colors and all sufficiently large orders remains undecided here.

**Formal proof.** The Lean predicate `ColoredF5.Valid` uses five distinct vertices and three memberships in indexed families. The set of the three chosen indices must have cardinality different from two. `ColoredF5.counterexample` negates (1). Theorems `ColoredF5.sharp` and `ColoredF5.equality` prove the maximum and classify all equality cases. `ColoredF5.Valid.gap` proves (2).

A separate script checked all 1,024 supports at five vertices and all 1,048,576 at six. For each support, all edges in a supported copy must be single. Coloring these alike and doubling every remaining edge attains the maximum for that support.

**Prior work.** Trureturing gives a [five-vertex repeated-star counterexample](https://the-omega-institute.github.io/trureturing-mdbook/Problems/wang-wang-yang-2026-two-colored-f5.html) to the same conjecture and a [Lean proof of the sharp two-layer maximum](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Hypergraphs/WangWangYangF5TwoLayerMaximum.html) for $n\geq6$. This development also treats equality cases, the small-order classification for arbitrary numbers of colors and the loss estimate in (2).

### References

[1] J. Wang, W. Wang and W. Yang. Hypergraph Turán Problem of the Generalized Triangle with Bounded Matching Number. Electronic Journal of Combinatorics 33(4) (2026), P4.18. [DOI](https://doi.org/10.37236/14444) · [Conjecture 23, p. 22](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p18/pdf/#page=22) · [Preprint, Conjecture 5.2](https://arxiv.org/abs/2507.04579).

[2] P. Keevash and D. Mubayi. Stability theorems for cancellative hypergraphs. Journal of Combinatorial Theory B 92 (2004), 163–175. [DOI](https://doi.org/10.1016/j.jctb.2004.05.003).
