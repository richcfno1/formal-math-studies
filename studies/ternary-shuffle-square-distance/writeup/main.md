# Linear deletion distance to shuffle squares in ternary words

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** Two disjoint subsequences of a word are called twins if they spell the same word. We prove that for every sufficiently large $n$ there is a ternary word of length $n$ in which every pair of twins leaves a positive constant fraction of the positions unused. Equivalently, the maximum deletion distance to a shuffle square satisfies $g(n,3)=\Theta(n)$. This gives a negative answer to the first question in Problem 4.1 of Basu and Ruciński. The proof encodes bits in the colors of runs and counts the possible vectors of run lengths. Lean 4 verifies the result, including the finite check for the two encoding blocks.

## 1   Main result

For a word $w$ of length $n$, write $f(w)$ for the greatest common length of two disjoint equal subsequences. They may interleave. We permit length zero. Deleting all other positions gives a shuffle square, and every deletion to a shuffle square arises this way. Thus

$$g(w)=n-2f(w),\qquad g(n,3)=\max_{w\in\{0,1,2\}^{n}}g(w).$$

Basu and Ruciński [1] proved $g(n,3)=\Omega(\sqrt{n})$ and asked whether $g(n,3)=o(n)$. Their question concerns the worst word at each length. It lies between the binary case, where the deficit is sublinear, and the case of four or more letters, where a linear lower bound was already known [1, 2].

**Theorem 1.** Set $M=2^{700000}$ and $C=172032M$. For all $n\geq C$ we have

$$\lfloor n/C\rfloor\leq g(n,3)\leq n. \qquad (1)$$

The purpose of these large constants is to make the counting inequalities transparent. We do not attempt to optimize the linear coefficient.

## 2   A binary word with few forward coincidences

All indices begin at zero. A forward match of length $m$ in a binary word $u$ of length $N$ consists of two strictly increasing lists $a_i,b_i$ of indices with

$$a_i<b_i,\qquad u_{a_i}=u_{b_i}\qquad(0\leq i<m).$$

The two lists may intersect. This freedom is useful because the match will be extracted from pairs of runs, each containing many positions.

**Lemma 2.** For each positive integer $s$ there is a binary word of length $64s$ with no forward match of length $63s$.

**Proof.** For $N=64s$ and $m=63s$, let $D$ be the number of increasing lists of $m$ indices. Color the selected indices independently with eight colors, leaving an additional symbol for unselected indices. The resulting nine-symbol word determines the list and all its colors. Hence

$$D\,8^{63s}\leq 9^{64s},\qquad D\leq 2^{16s},$$

where the second inequality follows from $9^{64}\leq2^{16}8^{63}$.

For a fixed pair of lists, a word admitting the match is determined by the $s$ bits outside the first list. Reading from right to left, at each position $a_i$ we copy the already known bit at $b_i$. Thus at most

$$D^2\,2^s\leq2^{33s}<2^{64s}$$

words admit such a match. This proves the lemma. $\square$

**Outline of the construction.** Each bit of $u$ will specify the colors of seven consecutive runs. If a pair of twins meets close to the largest possible number of distinct pairs of runs, we will recover a long forward match unless many odd runs have unused letters. If it meets fewer pairs, their multiplicities cannot encode all possible choices of the run lengths.

## 3   From two subsequences to a chain of run pairs

A run is a maximal nonempty interval of identical letters. Consider a word with $R$ runs of colors $c_0,\ldots,c_{R-1}$. Consecutive colors are different. A pair of twins of length $m$ has strictly increasing lists of positions $f_i,g_i$ and disjoint supports. Replace these lists pointwise by their minima and maxima.

The two new lists are strictly increasing, are disjoint and spell the same word. The union of the supports has not changed. In particular the smaller position in each pair now comes first. This is the monotone ordering in [1]. We use the ordered graph viewpoint of [3] to keep track of the runs.

Map each position to its run index. Combine identical pairs of indices and assign each distinct pair its multiplicity. Both coordinates are nondecreasing, so identical pairs occur consecutively. Write the resulting list as

$$(x_j,y_j),\quad 0\leq j<K,\qquad 0\leq x_j\leq y_j<R,\quad c_{x_j}=c_{y_j}.$$

We call the distinct pairs edges. A loop has equal coordinates. A run's weighted degree counts its used positions, with a loop contributing twice its weight. If $D=n-2m$, at most $D$ runs contain unused positions.

**Lemma 3.** The sums $S_j=x_j+y_j$ satisfy $S_{j+1}\geq S_j+2$, and $K\leq R$.

**Proof.** Distinct consecutive pairs increase the sum. An increase by one would keep one coordinate fixed and advance the other by one. The two consecutive colors on that side would then both equal the fixed color. This is impossible. Now all sums lie in $[0,2R-2]$, giving the bound on $K$. $\square$

Call a transition **tight** if the sum increases by exactly two. Its coordinate increments must be $(0,2)$, $(1,1)$ or $(2,0)$. A chain close to the size bound can afford few other transitions.

## 4   Recognizing a bit from four tight transitions

For a binary word $u$ of length $N$, prescribe the $R=7N$ run colors by concatenating the following blocks.

$$U_0=0102101,\qquad U_1=0120121. \qquad (2)$$

Adjacent colors differ, including across boundaries. The central run $a(p)=7p+3$ of each block is called its anchor. The **slot** of run $i$ is its offset modulo seven plus $7u_{\lfloor i/7\rfloor}$. Thus each slot is an integer from zero to thirteen. The two anchor slots are 3 and 10.

**Lemma 4.** Suppose an edge has two tight transitions before it and two after it. If its first coordinate is an anchor, the second coordinate has the same slot as the first.

**Proof.** We give the full finite test. For a slot $z$ let $A_d(z)$ be the possible new slots after moving $d$ steps forward, where $0\leq d\leq2$. Within a block add $d$. When crossing a boundary take the new offset or that offset plus seven. For a backward step subtract $d$ and apply the same boundary rule, with offsets reduced modulo seven.

Begin with pairs of equal color. A move from $(x,y)$ chooses one of the three increment pairs $(d,2-d)$ and takes any pair in $A_d(x)\times A_{2-d}(y)$ with equal color. The analogous backward moves use the backward rule. Keep a pair if at least one forward and one backward move lead to pairs retained at the previous step. Two rounds give these possible second slots.

| Radius | First slot 3 | First slot 10 |
| --- | --- | --- |
| 0 | $3,9,12$ | $0,2,5,7,10$ |
| 1 | $3$ | $0,7,10$ |
| 2 | $3$ | $10$ |

An actual chain with the specified transitions survives both rounds. Equivalently one can test two forward and two backward moves separately, as in the checked declaration `sync`. Both tests force the stated conclusion. $\square$

## 5   Counting the exceptions

Put $A_{j+1}=x_j+3$ and $B_{j+1}=y_j+3$ for $0\leq j<K$. Add endpoints $A_0=B_0=0$ and $A_{K+1}=B_{K+1}=R+6$. Let $T_i=A_i+B_i$ and

$$d_i=T_{i+1}-T_i-2,\qquad 0\leq i\leq K.$$

All $d_i$ are nonnegative, and the first and last are positive. Telescoping gives

$$\sum_{i=0}^{K} d_i=2R+10-2K.$$

For each positive $d_i$, mark every nonnegative integer in $[A_i-4,A_{i+1}+4]$. Its size is at most

$$A_{i+1}-A_i+9\leq d_i+11\leq12d_i.$$

The set $F$ of all marked integers therefore satisfies

$$|F|\leq24(R-K)+120. \qquad (3)$$

**Lemma 5.** If $p$ is a bit index and $z=a(p)+3$ is unmarked, there is an edge with first coordinate $a(p)$ and two tight transitions on either side.

**Proof.** Choose the first $l+1$ with $A_{l+1}\geq z$. Then $A_l<z\leq A_{l+1}$. Since $z$ is unmarked, $d_l=0$, so $0<l<K$ and $A_{l+1}-A_l\leq2$.

The two adjacent intervals for indices $l-1$ and $l+1$ also contain $z$ after expansion by four. Hence $d_{l-1}=d_{l+1}=0$. The next index $l+2$ exists since the last step has positive excess. We have $A_{l+2}\leq A_{l+1}+2\leq z+3$, so $d_{l+2}=0$ by the same reasoning.

If $A_{l+1}>z$, the first coordinate jumped from $a(p)-1$ to $a(p)+1$ with fixed second coordinate. The two neighboring colors of an anchor differ in both blocks. Thus $A_{l+1}=z$, and edge $l$ has the required property. $\square$

## 6   Recovering a forward match

Assume the run lengths are odd, except possibly for the last run. Let $P$ be the set of indices of runs other than the last with at least one unused position. Choose the binary word $u$ from Lemma 2, with $N=64s$.

**Lemma 6.** For every pair of twins in any word with these run colors and lengths,

$$s<24(R-K)+120+|P|. \qquad (4)$$

**Proof.** Call a bit index $p$ eligible if $a(p)+3\notin F$ and $a(p)\notin P$. By Lemmas 4 and 5 an edge has coordinates $a(p),a(q)$, with $q\geq p$ and $u_p=u_q$. Both its immediately preceding and following transitions must advance by $(1,1)$. Indeed, a move by two away from an anchor in either direction changes its color. Keeping the other coordinate fixed would break the color equality.

Suppose $p=q$. Both coordinates of the preceding edge are smaller than the anchor. Both coordinates of the next edge are larger. Monotonicity precludes any other edge at this run. Its used positions therefore come solely from a loop and are even in number. But every anchor precedes the last run, and an eligible anchor has odd length and no unused position. This contradiction gives $p<q$.

As $p$ increases over eligible indices, the corresponding edge indices increase strictly. Their second coordinates also increase strictly, because the very next step after each such edge increases both coordinates. Thus the pairs $(p,q)$ form a forward match.

There are fewer than $63s$ eligible indices by Lemma 2. On the other hand there are at least $64s-|F|-|P|$, since the anchor indices and their translates are distinct. Substitution of (3) gives (4). $\square$

This step explains the choice of odd lengths. They exclude a loop as the only edge at a fully used anchor. They place no restriction on how a twin may split any other run.

## 7   Counting realizable length vectors

Fix $t\geq1$ and set

$$s=192t,\qquad N=64s,\qquad R=7N=86016t.$$

Use the colors from Lemma 6. Choose the first $R-1$ run lengths independently in $\{1,3,\ldots,2M-1\}$. For any prescribed $n\geq 2MR$, make the last run fill the remaining length. It is positive and does not merge with its predecessor.

Suppose a word in this family has twins leaving fewer than $t$ positions unused. Then $|P|<t$. From (4) we obtain

$$K+|P|\leq R-t-1=:L. \qquad (5)$$

Indeed $24(R-K)>192t-120-|P|>191t-120\geq71t$. This gives more than enough room for (5).

**Lemma 7.** The number of input vectors of the first $R-1$ lengths admitting such twins is at most $2^{6R}(2M)^L$.

**Proof.** Encode three subsets of $[0,2R)$, each by $2R$ bits. The first two are

$$\{x_j+j:0\leq j<K\},\qquad\{y_j+j:0\leq j<K\}.$$

The shifted coordinates increase strictly. Sorting each set determines $K$ and recovers both lists by subtracting the ranks, starting at zero. The third set is

$$H=\{0,\ldots,K-1\}\cup\{R+i:i\in P\}.$$

Read $H$ in increasing order. For $j<K$ store the weight of edge $j$, except that a loop at the last run gets value zero. For an entry $R+i$ store the number of unused positions of run $i$. Pad the sequence with zeros to length $L$, which is possible by (5).

## 7.1   Decoding and the strict count

Except for the suppressed last loop, each recorded edge is incident to a run of length less than $2M$, so every stored value is in $[0,2M)$. A missing entry for an ordinary run means that all positions of that run were used. For each run other than the last, add its unused count to its weighted degree. This recovers its original length, including the contribution of each loop twice. The suppressed weight cannot affect these equations. The three sets and the $L$ values determine the vector, proving Lemma 7. $\square$

There are $M^{R-1}$ input vectors. With the chosen $M$, we have

$$6R+L<7R=602112t<700000t.$$

Consequently

$$2^{6R}(2M)^L< M^t M^L=M^{R-1}. \qquad (6)$$

Some vector is excluded from the encoding. In the associated ternary word every pair of twins leaves at least $t$ unused positions. This conclusion holds for every $n\geq2MR$, since only the last run had to be adjusted to the target length.

## 8   Proof of the main result

For $n\geq C$ put $t=\lfloor n/C\rfloor$. Then $t\geq1$ and $2MR=172032Mt=Ct\leq n$. By (6) some word has deletion distance at least $t$. All words have distance at most $n$. This proves (1). Moreover $n<C(t+1)\leq 2Ct$, so

$$\frac{n}{2C}\leq g(n,3)\leq n\qquad(n\geq C).$$

The order of growth is linear, and the proposed little-oh relation is false. $\square$

Only the ternary two-copy question is being answered here. The order of the binary worst case and the behavior of more than two copies are separate questions. The count supplies an existence proof and gives no practical method of producing short witnesses.

## 9   Formalization and independent checks

The formalization works with all ternary words of length $n$, represented by functions `Fin n → Fin 3`. The definition `Copies` uses two strictly increasing support maps, disjoint at every pair of indices. No pointwise ordering of the maps is assumed. The theorem `tidy` constructs an ordered pair with the same length.

| Lean declaration | Role in the proof |
| --- | --- |
| `best_attained` | A maximum pair exists |
| `code_exists` | The binary word of Lemma 2 |
| `compress` | Distinct run pairs in sorted order |
| `sync` | The two-step test of Lemma 4 |
| `Chain.regular` | Unmarked anchors in Lemma 5 |
| `sparse` | Inequality (4) |
| `hard_inputs` | Counting and decoding |
| `bridge` | From arbitrary twins to a record |
| `linear_from` | Explicit linear lower estimate |

The exact maximum over all words is `worst`. Mathlib's asymptotic relations on real sequences at infinity are used in `Twins.theta` and `Twins.problem41_false`. Separate tests checked 164 local transitions and 114,256 ordered twin pairs in every ternary word through length seven. The study metadata records the literature search.

### References

[1] A. Basu and A. Ruciński. [How far are ternary words from shuffle squares?](https://doi.org/10.26493/1855-3974.3211.86d) Ars Mathematica Contemporanea 25 (2025), P3.08. Definitions on pp. 1–2 and Problem 4.1 on p. 8.

[2] B. Bukh and L. Zhou. [Twins in words and long common subsequences in permutations](https://arxiv.org/abs/1307.0088). Israel Journal of Mathematics 213 (2016), 183–209.

[3] J. Grytczuk, B. Pawlik and A. Ruciński. [Shuffle squares and ordered nest-free graphs](https://arxiv.org/abs/2503.22043). arXiv:2503.22043v2 (2025), especially §§2 and 5.

## Reproducing the finite checks

From the study directory run `python -B scripts/check.py`. The computation is separate from the [formal verification](../README.md).
