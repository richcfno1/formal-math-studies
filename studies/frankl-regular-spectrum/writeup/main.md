# Two product arguments for Frankl's conjecture

## 1. Conventions and conclusion

Write $M=|F|$, $d_F(x)=|\{S\in F:x\in S\}|$ and $p_F(x)=d_F(x)/M$. The family is a finite set of distinct finite sets, closed under binary union, and has a nonempty member. Its support is the union of its members. A regular family has the same degree at every point of the support. Separation means distinct incidence columns. The [usual question](https://arxiv.org/pdf/1309.3297#page=1) asks whether $\max_x p_F(x)\ge 1/2$ always holds.

We prove equivalent formulations, leaving their truth undecided. One formulation compares two families that need not be disjoint. The other asks about a family with a prescribed maximum frequency and predictable behavior on all traces of bounded codimension. They meet in `Spectrum.pair_test`. The connection works without assuming that the input is regular.

We count a trace as a family of distinct rows. In Lean, an injection $e:Y\to X$ represents retaining the points in its image, with labels from $Y$. The image of $F$ under $S\mapsto e^{-1}(S)$ automatically merges duplicate rows.

## 2. From a universal bound to mixtures

Throughout this section suppose that the universal lower bound $a/b$ holds, with $b>0$. No value for this bound is supplied by the transfer theorem. For families $U,V$ let $U\vee V$ consist of all $A\cup B$ with $A\in U$ and $B\in V$.

### Dominant classes

Let $P$ be a finite collection of distinct families on a common finite set. Suppose some member of some family is nonempty and for each $A,B\in P$ some $C\in P$ contains $A\vee B$. Write $N$ for the maximum class size, $n=N-1$, and $L$ for the collection of classes of size $N$. Then some point $x$ satisfies

$$
a|L|N\le b\sum_{A\in L}d_A(x).
$$

Use $s+1$ disjoint copies of the ground and take $H_s=\bigcup_{A\in P} A^{s+1}$. The compatibility hypothesis gives closure under union. Let $D$ count all families on the ground with at most $n$ rows. The powers of distinct largest classes intersect only on tuples lying in the power of some family counted by $D$. Removing all such tuples from each largest class gives

$$
|L|N^{s+1}\le |H_s|+|L|D n^{s+1}.
$$

For a fixed copy $j$, direct counting gives

$$
d_{H_s}(j,x)\le N^s\sum_{A\in L} d_A(x)+|P|n^{s+1}.
$$

A violation of the desired inequality at every point has integer gap at least one. Applying the assumed bound to $H_s$ would imply
$N^s\le (a|L|D+b|P|)n^{s+1}$.
The lemma `FranklProduct.gap` chooses a finite $s$ violating this, including when $n=0$. Thus the largest classes are sampled with equal weights, counting a row once for each class containing it.

### Permuted products

Suppose distinct labels $\ell$ of a finite join-semilattice index distinct nonempty families $A_\ell$, with $A_\ell\vee A_m\subseteq A_{\ell\vee m}$. Use a finite list of labels $(\ell_j)_{j\in J}$, allowing repetition. Some listed family must contain a nonempty row. Require that for every listed label $\ell_j$ and every $v>\ell_j$ we have $|A_v|<|A_{\ell_j}|$.

For each label vector $w$ above a permutation of the list, take the box $\prod_j A_{w_j}$. These boxes are distinct by nonemptiness and injectivity of the label assignment. Coordinatewise joins preserve the condition on $w$, so the boxes are compatible. The maximum boxes correspond exactly to permutations of the list. A strict increase over any such permutation reduces a factor size and increases none.

Apply the dominant-class result. By symmetry of the label orbit, averaging one position over all distinct permutations gives the same result as averaging all positions in the original list. Some point satisfies

$$
\frac1{|J|}\sum_{j\in J} p_{A_{\ell_j}}(x)\ge a/b.
$$

The formal statement clears denominators with the product of the listed family sizes. Repeated labels encode rational weights.

### The pair criterion

Take labels $0<1$, families $U,V$ both union-closed, $0<|V|<|U|$ and $U\vee V\subseteq V$. For integers $m,n\ge0$ with $m+n>0$ the conclusion becomes

$$
\max_x \frac{m p_U(x)+n p_V(x)}{m+n}\ge a/b.
$$

The zero-weight cases are included. If only $V$ has positive weight, it has a nonempty member because $U$ has at least two members and $V$ absorbs unions with them. Splitting a family at a point of frequency strictly between zero and one half gives exactly such a pair. This permits every rational choice of the new pivot probability. Compare [Jahangiri's tilted entropy method](https://arxiv.org/abs/2612.17059), which uses a scalar condition on the tilt. The argument here is a transfer from a universal bound and uses no entropy estimate.

At the half threshold use $m=n=1$. Conversely, assume every such pair has some $x$ with $p_U(x)+p_V(x)\ge1$. For an arbitrary input $F$ take $U=F\cup\{\varnothing\}$ and $V=F\setminus\{\varnothing\}$. Put $s=|V|>0$. Both degrees at $x$ equal $d_F(x)$. The pair inequality gives $s(s+1)\le (2s+1)d_F(x)$, forcing $2d_F(x)>s$. Integrality gives $2d_F(x)\ge s+1\ge |F|$.

## 3. Exact realization with controlled deletions

Let $0\le a<b$ be integers and fix any positive integer $k$. The two assertions below are equivalent.

- Some union-closed family with nonempty support has maximum frequency strictly below $a/b$.
- A separating union-closed family on more than $k$ points has maximum frequency exactly $a/b$ and satisfies the trace conditions below.

The equivalence holds separately if both assertions require regularity. The family in the second assertion and every trace deleting $t\le k$ points contain the full set and all one-point complements on their respective grounds. The trace loses exactly $t$ rows and each surviving point loses exactly $t$ occurrences. The minimum number of omissions stays the same, so the maximum degree decreases by exactly $t$ too.

### Keeping track of omissions

Take the support as the ground. It belongs to the family by finiteness and closure. Let $n$ be the number of points, $m$ the number of rows and $r$ the minimum number of omissions of a point. Put $c=b-a>0$. The strict inequality in the first assertion says $cm<br$. In particular $m\ge2$.

The disjoint square of the family consists of all ordered pairs of rows on disjoint copies of the ground. It takes $(n,m,r)$ to $(2n,m^2,rm)$. Hence $br-cm$ is multiplied by $m$. After an initial square there are at least four rows. Repeated squaring can therefore achieve

$$
cM+BN\le bR
$$

for any prescribed positive integer $B$, where $N,M,R$ are the new point, row and omission counts. The proof uses induction on a finite number of squarings. The square preserves regularity when present.

### Adding one omission

Replace each point by a block of at least two copies, with $s$ points in total. Lift each row by taking whole blocks. Adjoin all $s$ one-point complements. A lifted row omits either zero points or at least two, so the new rows are distinct from the old ones. Unions involving a new row give that row or the full set. The parameter change is

$$
(n,m,r)\longmapsto(s,m+s,r+1).
$$

Indeed, every copy of a given point inherits all its omissions and acquires exactly one more. Arbitrary $s\ge 2n$ are possible by assigning the excess copies to one point. The one-point complements separate all columns.

If each block has at least $k+2$ copies, after deleting up to $k$ points every block retains at least two. Restricting the lifted rows just shortens the blocks. The complements indexed by deleted points collapse onto the full row, while the other complements remain distinct. This proves the trace conditions. All original point types survive, including a type that attains the minimum number of omissions.

### Reaching the target exactly

Choose $B=c(k+2)4^c$ before squaring. Take $0\le z<c$ so that $R+z+1$ is divisible by $c$. The target row count

$$
T=b(R+z+1)/c
$$

is integral, and $T-M\ge (k+2)4^c N$.

Use $z$ intermediate rounds of adding one omission, doubling the ground each time. In the last round use all remaining rows as one-point complements. A budget of $(k+2)4^z N$ rows is sufficient. For $z=0$ this is immediate. For $z>0$ the first round uses $2N$ and leaves at least $(k+2)4^{z-1}(2N)$ for the remaining rounds. Thus the final round can give every block at least $k+2$ copies. We obtain exactly $T$ rows, minimum omissions $R+z+1$, and maximum frequency $a/b$. No coprimality is needed.

In the reverse direction a trace with $t$ points deleted has $T-t$ rows and maximum degree $d-t$, where $bd=aT$. Hence

$$
a(T-t)-b(d-t)=(b-a)t.
$$

Taking $t=1$ gives a strict violation on nonempty support. This is why the equivalence needs $k>0$. In a regular family with $a/b=1/2$, the trace has $2d_{\mathrm{trace}}(x)+t=|\mathrm{trace}|$ at **every** surviving point.

### A small example

On four points take the empty set, the full set and the four triples. This is one round of the construction from the one-point Boolean family. Every point occurs four times in six rows. Deleting any point leaves five distinct rows and degree three at each surviving point. Deleting any two gives the two-point Boolean family with degree two in four rows. The example realizes the threshold $2/3$ with $k=2$. It satisfies Frankl's conjecture.

## 4. Scope and prior work

The exact-frequency argument is related to [Mira's theorem and singleton-complement construction](https://github.com/Mira-Cult/math/blob/e0f9cb2e03045303d44c3dd2002ed0d7418c5465/notes/combinatorics/union-closed-families/manuscripts/regular-frequencies.md) and [Peng's Theorem 1.2 and Appendix E](https://hexagonmath.org/pdf/2612.00255v1#page=2). The former treats exact regular frequencies, prescribing empty-set conventions and asymptotic properties. Our finite proof starts with a strict violation, iterates one type of addition, and simultaneously controls all bounded traces. It makes no assertion about attaining the infimum of the frequency spectrum. It does not formalize either external result.

The two Lean encodings agree by explicit conversion in `Spectrum.boolean_iff`. The proof using finite sets removes unused points by restricting to a maximum-size row, which contains every other row by union closure. The product proof uses Boolean rows with coordinatewise disjunction. The checks use natural numbers with all denominators cleared.

The pair criterion still requires a point working for the sum of two frequencies. Separate frequent points in the two families do not ensure this. The trace construction requires a strict violation as its seed. Neither argument supplies a counterexample or proves the half bound.
