# How far can a smallest weak family be from a product?

## 1. A finite obstruction

We use the [union-closed sets conjecture in Bruhn and Schaudt, Section 1](https://arxiv.org/pdf/1309.3297#page=1), with at least one nonempty member. A row is a finite set. A family is a finite set of distinct rows. A point type may be infinite because each family uses only finitely many points. The linear order in Lean supplies decidable equality.

Write $d_i(H)$ for the number of rows of $H$ containing $i$. A counterexample $F$ is union-closed and satisfies $2d_i(F)<|F|$ for all $i$. Erasing the empty row, if present, leaves a nonempty union-closed family $G$ with

$$
\varnothing\notin G,\qquad 2d_i(G)\le |G| \quad\text{for all }i.
$$

We call such a family weak. Conversely $G\cup\{\varnothing\}$ is a counterexample for every weak $G$. Minimize $M=|G|$ over all weak families on the same point type. This is the only minimality requirement. In particular, any nonempty union-closed family of fewer than $M$ nonempty rows has a strict majority point.

We have $M\ge4$. Take a point of a row $a$ and a row $b$ missing that point. Any point of $b$ occurs in the two distinct rows $b$ and $a\cup b$. Also $M$ is even. Otherwise erase a row of minimum size. Two surviving rows cannot generate it, and all degrees were at most $(M-1)/2$. This contradicts minimality. For related minimality and parity arguments see [Long, Section 2](https://hexagonmath.org/pdf/2612.01184v8#page=2).

## 2. Rectangles and section sizes

Fix a nonempty finite coordinate block $T$ and put $N=2^{|T|}$. Each row $g$ splits uniquely into its outside trace $x=g\setminus T$ and its tag $s=g\cap T$. Set

$$
W_x=\{s\subseteq T:x\cup s\in G\},\qquad w_x=|W_x|
$$

for $x$ disjoint from $T$. Let $P$ be the set of nonempty observed traces. The empty trace can carry mass, but $w_\varnothing<N$ because $G$ omits the empty row.

For any base $Q$ of outside traces define $R(Q,T)=\{x\cup s:x\in Q,\ s\subseteq T\}$. In Lean, `distance_eq` gives

$$
L(Q)=|G\triangle R(Q,T)|=M+N|Q|-2\sum_{x\in Q} w_x.
$$

The main claim is $L(Q)\ge N+2$ whenever $Q$ has at least two members and none is empty. No closure or observation assumption is made on $Q$.

The proof first works with a table of integers. The table records $P,w,M,N$ when $|P|\ge2$. Its precise conditions are in [TableDefs.lean](../lean/TableDefs.lean). We have $M\ge4$, $N\ge2$, $1\le w_x\le N$ on $P$, and

$$
M-N<\sum_{x\in P}w_x\le M,\qquad
2\sum_{x\in P,\ i\in x} w_x\le M.
$$

The family $P$ is union-closed, contains no empty row and inherits the strict majority condition for smaller closed subfamilies. The extra information about the operation is

$$
W_x\cap W_y\subseteq W_{x\cup y},\qquad
w_x+w_y\le N+w_{x\cup y}. \tag{1}
$$

Indeed the union of two rows with a common tag retains that tag. This inequality will account for the entire cost of a failure of closure in a candidate base.

## 3. Closed candidates

For nonempty union-closed $Q\subseteq P$ suppose $L(Q)<2N$. Then $|Q|<M$, since otherwise $L(Q)\ge N|Q|-M\ge (N-1)M\ge 2N$. A strict majority point $i$ in $Q$ gives

$$
\sum_{x\in Q}w_x\le M/2+N(|Q|-d_i(Q)),\qquad
L(Q)\ge N(2d_i(Q)-|Q|).
$$

Thus $L(Q)\ge N$ and $|Q|$ is odd. We can rule out equality.

* If $Q\ne P$, adjoin a largest missing row by cardinality. Its union with any retained row is either itself or already present. The cost goes up by $N-2w_x<N$ at most.
* If $Q=P$ and all rows are full, $L(P)=M-\sum_P w_x<N$, a contradiction. Otherwise erase a partial row of smallest cardinality. Every proper subrow in $P$ is full. By (1) two such subrows cannot generate the erased row. At least one row remains, and the cost change $2w_x-N$ is strictly less than $N$.

Starting at equality would produce a nonempty closed candidate of even size below cost $2N$, contradicting the parity conclusion. This proves `closed_strict`.

## 4. A missing union

Among all $Q\subseteq P$ the choice $C=\{x\in P:2w_x>N\}$ minimizes cost, since adding a row changes the cost by $N-2w_x$. This choice need not be union-closed.

Suppose $C$ misses $z=x\cup y$ for $x,y\in C$ and $L(C)\le N$. The three distinct traces contribute

$$
(N-w_x)+(N-w_y)+w_z\ge N
$$

by (1). All terms of the cost decomposition

$$
L(C)=\left(M-\sum_P w_t\right)+\sum_{t\in C}(N-w_t)+\sum_{t\in P\setminus C}w_t
$$

are nonnegative. Hence $P=C\cup\{z\}$ and every retained trace other than $x,y$ is full. Now $L(P)=L(C)+N-2w_z<2N$, so $P$ must be odd.

But $w_x<N$, since otherwise (1) gives $w_z\ge w_y>N/2$. Neither $y$ nor $z$ is contained in $x$, so every proper subrow of $x$ in $P$ is full. As before $P\setminus\{x\}$ is nonempty and closed. Its cost is

$$
L(C)+2(w_x-w_z)\le N+2(N-w_y)<2N.
$$

This time its size is even, a contradiction. The proof uses the shared-tag bound exactly where counting only the number of traces would lose information.

If $C$ is nonempty and closed, Section 3 applies. If $C$ is empty, $L(C)=M$, and each nonempty candidate costs at least as much as one of its singletons. Every singleton is closed. We obtain two statements for abstract tables.

* `table_strict` gives $L(Q)>N$ for all $Q\subseteq P$ when $M>N$.
* `nonempty_strict` gives $L(Q)>N$ for all nonempty $Q\subseteq P$ without any comparison of $M$ and $N$.

## 5. Arbitrary bases and the empty trace

Suppose $|Q|\ge2$ and $\varnothing\notin Q$. Restricting $Q$ to observed traces preserves the overlap sum and can only decrease the cost. If at least two traces remain, apply the table result. If at most one remains, the overlap is at most $M/2$ by using any point of that trace. Hence $L(Q)\ge2N$. This argument works even if $|P|<2$. Both $M$ and $N$ are even, so the strict bound rounds up to $N+2$.

There is a useful extension when $2w_\varnothing\le N$. Removing the empty trace from the candidate cannot increase the cost. If $M\le N$, every nonempty trace has weight at most $M/2\le N/2$, so the empty base is optimal. If $M>N$, at least two nonempty traces must occur since the empty trace and a single nonempty trace together could carry at most $N/2+M/2<M$. The table result now covers even the empty base. We get

$$
L(Q)\ge\min(M,N+2)
$$

for every base, including those containing the empty trace. The condition is explicit in `all_bases`. For context, the separate [cube density study](https://github.com/richcfno1/formal-math-studies/pull/146) gives $3w_\varnothing+1\le N$ by applying its thinness and block estimates after adjoining and then removing the empty row. This last connection is a mathematical observation outside the local Lean dependency graph.

## 6. One-coordinate pairs and equality

Fix $T=\{i\}$. The singleton row $\{i\}$ cannot occur in a weak family. Adjoining $i$ would inject all rows missing $i$ into the containing rows other than the singleton. Thus the empty trace is absent. Let $D$ consist of the lower endpoints of the pairs $x,x\cup\{i\}$ in $G$. The full rectangle over $D$ consists exactly of the paired rows. The bound for this rectangle gives

$$
|\{g\in G:g\triangle\{i\}\notin G\}|\ge4.
$$

Here $M\ge4$ allows the case $D=\varnothing$. In terms of matched pairs the result reads $2|D|\le M-4$.

For any block, if $Q$ is a nonempty, even, union-closed family of nonempty rows of size less than $M$, some outside point $j$ has $2d_j(Q)-|Q|\ge2$. Its imbalance in $R(Q,T)$ is at least $2N$. Each change of one row alters the imbalance by one. If the distance is at most $2N$, it is exactly $2N$, the column $j$ is balanced in $G$, and every row of $R(Q,T)\setminus G$ contains $j$ while every row of $G\setminus R(Q,T)$ omits $j$.

In the one-coordinate case suppose exactly four rows are unpaired. Take any nonempty even closed $Q$ with $D\subseteq Q\subseteq P$ and $|Q|<M$. Each extra trace after $D$ has at least one original row, so the distance is still at most four. By the preceding equality test there is a balanced $j\ne i$ such that on each unpaired row $g$,

$$
j\in g\quad\Longleftrightarrow\quad g\setminus\{i\}\in Q.
$$

Indeed including its trace adds its missing partner, and excluding it deletes the row. Thus distinct admissible bases require distinct patterns of balanced columns. The theorem `forced_pattern` supplies this witness separately for every admissible base.

## 7. Sharpness and scope

The relaxed integer table is satisfiable. On two points take all three nonempty traces, with weights $1,1,3$ on the singletons and the pair respectively. Set $M=8$ and $N=4$. The remaining mass is 3 and each column has weighted degree 4. The heavy base consists of the pair alone and has cost $8+4-6=6=N+2$. [Sharp.lean](../lean/Sharp.lean) checks all table conditions including the subfamily requirement.

This sharpness concerns the relaxed table bound. Its empty-trace mass even exceeds $N/2$. It gives no example of a weak family and establishes no sharpness for bases of size at least two. The unrestricted Frankl conjecture would require ruling out the remaining smallest weak families, or exhibiting one.
