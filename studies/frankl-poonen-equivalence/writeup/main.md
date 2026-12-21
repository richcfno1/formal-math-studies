# Why the half bound would force equality only on power sets

## The two assertions

Write $F$ for a finite family of distinct subsets of a finite set $I$. The union of any two members must belong to $F$. Let $m=|F|$ and $d_i=|\{x\in F:i\in x\}|$. Columns $i,j$ are equal when they belong to exactly the same rows.

Frankl's assertion requires some $2d_i\ge m$ whenever at least one row is nonempty. [Poonen's strict-majority assertion, as stated in Conjecture 14 of the survey](https://arxiv.org/pdf/1309.3297#page=14), says that a nonempty family on its support with distinct columns and $2d_i\le m$ for all $i$ must be the full power set. The equality statement uses the support because extra points that never occur do not affect frequencies.

We show that the universal assertions imply one another. In the forward direction the half bound is used for auxiliary families on larger ground sets. A half bound known just on $I$ would not justify this step.

## A sufficient test for a strict majority

Assume Frankl's assertion. Partition $F$ by a map $t$ into a finite join-semilattice $L$, with $t(x\cup y)=t(x)\vee t(y)$. Require all fibers $A_l$ to be nonempty and put $n_l=|A_l|$. For independent uniform rows $X,Y$ write $S=t(X)$ and $T=t(Y)$. Choose any function satisfying

$$
g(a,b)\ \ge\ \log n_l \quad\text{whenever } a\le l,\ b\le l .
$$

Then the following implication holds for $F$ with some nonempty member.

$$
\mathbb E g(S,T)<\mathbb E\log n_S
\quad\Longrightarrow\quad
\max_i 2d_i>m. \tag{1}
$$

The definition `Decrease` multiplies the comparison by $m^2$. The upper bound must work for every common upper label because a union can involve more than two rows.

### The single-column calculation

Let $t(x)$ record membership of a used point occurring less than half the time. The counts at $1,0$ are $a,b$ respectively, with $0<a<b$. Set $g=\log a$ when at least one input is $1$, and $\log b$ otherwise. The difference between the right and left expectations in the premise of (1), multiplied by $m^2$, is

$$
ab(\log b-\log a)>0.
$$

Consequently **every used column is balanced** whenever $F$ has no strict majority.

### The two-column calculation

Take two balanced columns. The patterns $00,01,10,11$ occur $a,b,b,a$ times respectively. The $11$ pattern occurs because both points are used and we can take a union. Suppose $4a<m$, so $b>a>0$. Put $g=\log a$ when the join of the two input labels is $11$, and $\log b$ otherwise. The probability of that join is

$$
1-2(1/2)^2+(a/m)^2=\tfrac12+(a/m)^2.
$$

The scaled difference is now $(2b^2-a^2)(\log b-\log a)>0$. By (1), in the absence of a strict majority every two used columns occur together in **at least** $m/4$ rows.

## Induction in the absence of a strict majority

Call a pattern admissible when it has zero in every unused column and agrees on every pair of identical columns. Each row is admissible. We prove that every admissible pattern is present by induction on the family size. If no column is used, nonemptiness gives the unique all-zero row.

Fix a used column $i$ and let $F_0,F_1$ be the rows missing and containing it. Their sizes are $m/2$. The two-column calculation implies that a used column $j$ occurs in at most $m/4$ rows of $F_0$. Thus $F_0$ is a smaller union-closed family with no strict majority. Its surviving columns are balanced by the single-column calculation, so they occur $m/4$ times in each half. A used column that vanishes on $F_0$ agrees with $i$ by equality of counts. This also proves that two distinct used columns have exactly $m/4$ joint occurrences in $F$.

No two distinct surviving columns can become identical on $F_0$. Otherwise their $m/4$ joint occurrences there exhaust their allowance in $F$, yet the union of one such row and any row of $F_1$ gives another joint occurrence.

Restrict a pattern by setting all columns absent from $F_0$ to zero. We just showed that every admissible pattern restricts to an admissible pattern of $F_0$, hence to a row there by induction. The restriction together with the bit at $i$ determines the original pattern. Restriction therefore injects $F_1$ into $F_0$, and the equal sizes make it a bijection. Both choices of the bit are present for every restricted pattern. This proves `Bound.patterns`. When all columns are distinct and used, every pattern is admissible.

Conversely, remove unused columns and retain one representative for each distinct used column. This projection is injective on rows, preserves the retained frequencies and commutes with union. The projected family has at least one column if a nonempty member existed. If all frequencies were strictly below half, Poonen's assertion would force the full power set, where toggling a column pairs rows containing it with rows missing it. This contradiction proves Frankl's assertion.

## Finite proof of the projection test

### Step 1. Transfer to maximum classes

Suppose $\mathcal P$ is a finite collection of classes of rows, at least one of which contains a nonempty row. For each $A,B\in\mathcal P$ there is a $C\in\mathcal P$ containing all unions of a row from $A$ with a row from $B$. Let $N$ be the maximum class size and $q$ the number of classes of size $N$. Frankl's assertion implies that some point $i$ satisfies

$$
2\sum_{A\in\mathcal P,\ |A|=N} d_i(A)\ \ge\ qN.
$$

Indeed, take the union of the Cartesian powers $A^{k+1}$ over all classes. This is union-closed. Two distinct maximum classes meet in at most $N-1$ rows, and every smaller class also has size at most $N-1$. The total row count is at least $qN^{k+1}-C(N-1)^{k+1}$ for a fixed integer $C$. At any one copy of point $i$ the count is at most

$$
N^k\sum_{|A|=N}d_i(A)+|\mathcal P|(N-1)^{k+1}.
$$

If the proposed inequality failed at every point, integrality would give a gap of at least one at every point. Choose $k$ with $N^k>(C+2|\mathcal P|)(N-1)^{k+1}$ and apply Frankl to the product. The bounds contradict one another. The code uses the number of all possible small classes times $q$ for $C$. The proof of `gap` uses natural powers and includes $N=1$.

### Step 2. Products indexed by permutations

Start with nonempty classes $A_l$ labeled by a finite join-semilattice, whose unions are contained in the class of the join. Take a finite list of labels $t_j$, $j\in J$, and write $f_j=\log |A_{t_j}|$. Suppose $g_{jk}$ bounds the log size of every class above both $t_j$ and $t_k$ and

$$
\sum_{j,k}g_{jk}<|J|\sum_j f_j. \tag{2}
$$

For each permutation $e$ of $J$ take one disjoint copy of the ground set. At position $j$ form the product $B_j=\prod_e A_{t_{e(j)}}$. All these products have the same size by symmetry. For any distinct $j,k$,

$$
\sum_e g_{e(j),e(k)}<\sum_e f_{e(j)}.
$$

Indeed, distinct positions sample a uniform ordered pair without replacement. Removing diagonal pairs from (2) preserves the strict inequality of averages since $g_{jj}\ge f_j$. The Lean proof uses reindexing of finite sums.

Include in the cover every product whose label word is above two different position words, as well as the original products. This is closed under taking the join of two words. By the last inequality, all additional products have strictly smaller cardinality. In particular the original products are distinct, since any common row lies in the product of the two joined words. Step 1 applied at a point in some block $e$ now yields a point $i$ with

$$
2\sum_j p_i(A_{t_j})\ge |J|,\qquad p_i(A)=d_i(A)/|A|.
$$

Here some selected class must contain a nonempty row. For any fixed $e$, the list $e(j)$ runs through all positions precisely once.

### Step 3. Make the conclusion strict

Repeat the list $r$ times, then add a single new bottom label with the single empty row as its class. Use a fixed upper bound $M$ on log sizes for pairs involving this symbol. The old gap in (2) scales by $r^2$, and only $2r|J|+1$ ordered pairs involve the new symbol. Hence (2) still holds for sufficiently large finite $r$. Step 2 gives

$$
2r\sum_j p_i(A_{t_j})\ge r|J|+1.
$$

Finally index the original list by the rows of $F$ and use the fibers as classes. Label $l$ occurs $n_l$ times, so $\sum_j p_i(A_{t_j})=\sum_l d_i(A_l)=d_i$. This proves (1).

## Relation to existing arguments

[Mira's nonattainment note](https://github.com/Mira-Cult/math/blob/main/notes/combinatorics/union-closed-families/manuscripts/nonattainment.md) uses prescribed compositions and a product construction. [Mira's random-family note](https://github.com/Mira-Cult/math/blob/main/notes/combinatorics/union-closed-families/manuscripts/random-families.md) gives an alternative derivation of (1). Take the random family $A=A_S$ in equation (2) there. When the maximum mean frequency is at most $1/2$, that equation under Frankl's assertion gives $\mathbb E\log |A_S\vee A_T|\ge\mathbb E\log |A_S|$. Since $A_S\vee A_T\subseteq A_{S\vee T}$, this precludes a strict drop. The proof above derives the needed test directly and does not invoke the random-family theorem in Lean.

The proof uses Cartesian powers, permutation symmetry and elementary properties of logarithms. It uses no unproved arithmetic tensor geometry statement. The reduction does not establish that every union-closed family with a nonempty member has a point of frequency at least half.
