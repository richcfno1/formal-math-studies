# Minimum lengths of crucial abelian power-free words

> Technical note for the Lean formalization. The main statement is [`Minimum.glen_halldorsson_kitaev`](../lean/Minimum.lean). This study has not undergone journal peer review.

**Result.** We determine the shortest length of a crucial word avoiding abelian $k$-th powers on an alphabet of size $n$, for $k\geq4$ and $n\geq100k^2$. Prefix comparisons between right extensions force two ordinary letters to constrain every rare letter. Among three or more rare letters, the allowed ratios of block multiplicities collapse to two endpoints. A divisibility argument then bounds the total shortfall from uniform multiplicity. We also give an explicit construction whose distinct prefixes have distinct count vectors modulo $k$. Both bounds are formalized in Lean 4.

## 1   The exact minimum

An abelian $k$-th power consists of $k$ consecutive nonempty blocks that are permutations of one another. A word on the letters $1,\ldots,n$ is **crucial** if all these letters occur, no factor is an abelian $k$-th power and appending any one of the letters creates such a power. The new power must end at the appended letter. Write $\ell_k(n)$ for the minimum length.

**Theorem 1.** For every $k\geq4$ and $n\geq100k^2$,

$$ \ell_k(n)=k^2(n-1)-k-1. \qquad (1) $$

This proves Conjecture 1 of Glen, Halldórsson and Kitaev [1, p. 94]. The threshold in the theorem is sufficient. Its optimal value remains undetermined. The upper bound for $n\geq4$ was established in [1, Thm. 11]. Our variant works for $n\geq3$ in the stated range of $k$.

Avgustinovich et al. [2, Thm. 1] obtained the lower bound $k^2n-(2k^3-3k^2+k+1)$ for $n\geq2k-1$. Thus the coefficient of $n$ was known. The issue is the additive term. Our lower bound uses only the suffix condition on each extension, even when internal abelian powers are allowed. All parameters below are integers.

## 2   Comparing completions

Read a word $w$ from right to left. For each letter $i$, choose any block width $p_i$ that works after appending $i$. In reverse order the completed power is a prefix of $i\,w^{\mathrm{rev}}$. Write $M_i(x)$ for the number of copies of $x$ in each block, and $\delta_{ix}$ for the indicator of equality. In the unextended reversed word, the prefix of length $tp_i-1$ contains exactly

$$ C(i,t,x)=tM_i(x)-\delta_{ix},\qquad 1\leq t\leq k. \qquad (2) $$

If $tp_i\leq sp_j$, then $C(i,t,x)\leq C(j,s,x)$ for every $x$. Conversely, a strict inequality in one coordinate forces the corresponding strict order of lengths. The diagonal $M_i(i)$ is positive since the first block contains the appended letter.

If $i\neq j$ and $p_i\leq p_j$, comparison at $t=s=1$ gives $M_i(j)<M_j(j)$. Comparison at $t=s=k$ gives $M_i(x)\leq M_j(x)$ for every $x$, as a loss of one count cannot offset a difference of $k$. In particular all widths are distinct.

Let $N$ have largest width, put $y_x=M_N(x)$ and $\tau=y_N$, and set $B=k-1$. A letter $x\neq N$ is **rare** if $y_x<k$. Denote their set by $R$. Each $y_x$ is positive. We aim to prove

$$ kn\leq p_N+k+1. \qquad (3) $$

**Lemma 2.** We have $|R|\leq2k$.

For each $i\in R$ form $q_i=\lfloor(kp_i-1)/p_N\rfloor$, an integer between $0$ and $k-1$. Suppose three of these indices, in increasing width order $i,j,l$, have value $q$. At the two outer prefixes the $j$-counts are $kM_i(j)$ and $kM_l(j)$. We can locate both counts because

$$ qp_N < kp_i < kp_l \leq (q+1)p_N. $$

In particular, they lie between $qy_j$ and $(q+1)y_j$ by (2) for row $N$, using zero as lower bound when $q=0$. Yet $M_i(j)<M_j(j)\leq M_l(j)$, so the increase is at least $k>y_j$. This contradiction gives the lemma.

## 3   Two ordinary letters

Suppose $p_N<kn$, as otherwise (3) holds. Let $G$ consist of the nonterminal letters $i$ with $y_i=k$ and $2p_i\geq n$. For each letter $x$, the quantity $k+1$ is bounded above by $y_x$, plus $k+1$ if $x\in R\cup\{N\}$, plus one if $2p_x<n$, plus one if $x\in G$. Indeed these cases cover every $x$ with $y_x\leq k$. There are at most $(n+1)/2$ distinct positive widths below $n/2$. Since $\sum y_x\leq p_N$, summation gives

$$ n(k+1)\leq p_N+(k+1)(2k+1)+(n+1)/2+|G|. $$

Substituting $p_N<kn$ gives

$$ |G|>(n-1)/2-(k+1)(2k+1)>6k^2 $$

for $n\geq100k^2$. The indices $\lfloor3kp_i/n\rfloor$ for $i\in G$ are below $3k^2$. Three letters $u,i,r$ share one index, ordered by $p_u<p_i<p_r$. We have $3k(p_r-p_u)<n\leq2p_u$, hence $Bp_r\leq kp_u$. Comparison in coordinate $i$ gives

$$ B M_r(i)\leq k M_u(i),\qquad M_u(i)<M_i(i)\leq M_r(i)\leq k. $$

Thus $BM_i(i)\leq k(M_i(i)-1)$ and $M_i(i)=k$. Comparing this diagonal count at $k$ to row $N$ at $B$ gives $kp_i>Bp_N$ because $k^2-1>Bk$. For all $x$,

$$ B y_x\leq kM_i(x)+\delta_{Nx}. \qquad (4) $$

For $e\in R$ this forces $M_i(e)=y_e$, since $k(y_e-1)<By_e$. It follows that $p_e<p_i$ by strict increase into the diagonal. For $r$, (4) and $M_i(r)<M_r(r)\leq k$ give $M_i(r)=B$. For $N$, (4) and $M_i(N)<\tau$ give $\tau\geq B$. These conclusions supply two comparison rows, $i$ and $N$, with identical rare entries and different entries $B,k$ in column $r$.

## 4   Constraints on a pair of rare letters

For $e\in R$ put $b_e=M_e(r)\leq B$. In discussing distinct $e,q\in R$ abbreviate $b=b_e$, $x=M_e(e)$, $y=y_e$, $z=M_e(q)$ and $Y=y_q$. Use $X=M_q(q)$ and $Z=M_q(e)$ for the opposite row. Comparisons in column $r$ with rows $i,N$ show, for $1\leq t,s\leq k$,

$$ sB<tb\ \Longrightarrow\ sy+1\leq tx,\quad sY\leq tz, \qquad (5) $$

$$ tb<sk\ \Longrightarrow\ tx\leq sy+1,\quad tz\leq sY. \qquad (6) $$

If $b>0$, take $(t,s)=(k,b)$ in (5) and $(B,b)$ in (6). Also $by\leq Bx$, since otherwise (5) with $(y,x)$ would give $xy+1\leq yx$. We obtain

$$ by\leq Bx\leq by+1,\quad by+1\leq kx,\quad Bz\leq bY\leq kz. \qquad (7) $$

**A strict determinant inequality.** We always have $zZ<xX$. For $z>0$, compare row $e$ at $X$ and row $q$ at $z$. Coordinate $q$ is larger in the former by one, so $Xx-1\geq zZ$. For $z=0$ the claim follows from positivity.

**Exceptional rows.** Call $e$ flat if $BM_e(j)=b_e y_j$ for all $j\in R$. Two flat rows would have $zZ=xX$. Every row with $b=B$ is flat. Indeed (5) gives $kM_e(j)\geq B y_j$ for each $j$, forcing equality $M_e(j)=y_j$ as $y_j<k$.

**When the entry in column r vanishes.** If $b=0$, (6) at $(k,1)$ gives $x=1$, $y=B$ and all $z=0$. Two such rows give opposite strict comparisons at $t=s=k$. Thus every other row has $b_q>0$. Compare $e$ at $k$ to $q$ at one in column $r$. It follows that $Z\geq k-1=B$, so $BZ\leq b_q y$ forces $b_q=B$. There can be at most one other rare letter.

## 5   Pair sums and a forbidden interval

**Lemma 3.** Distinct rare letters satisfy $y+Y\geq B$. When $b_e,b_q>0$ they also satisfy $y\neq Y$.

A row with $b_e=0$ or $b_q=0$ already gives the sum bound. Otherwise $zZ<xX$ implies, after interchanging $e,q$ if needed, $D=xY-zy>0$. Indeed, multiplying the two opposite weak inequalities would give $xX\leq zZ$ after cancelling $yY$.

Suppose $y+Y<B$. Take $t=y+Y$ and $s=x+z$. Both are admissible since $x\leq y$ and $z\leq Y$. We have $tz<sY$, hence $tb\leq sB$ by (5). This yields $bY-Bz\leq Bx-by\leq1$. Now

$$ B\leq BD=(Bx-by)Y+(bY-Bz)y\leq Y+y, $$

a contradiction. To prove distinctness suppose $y=Y$. By (7), $Bx\leq kz+1$. If $x>z$, then $B\leq z+1\leq x\leq B$. This forces $x=y=B$, $z=B-1$ and $b=B$ by $B^2\leq bB+1$, contradicting flatness. Thus $x\leq z$ and likewise $X\leq Z$, impossible.

**Lemma 4.** If $|R|\geq3$ then every $b_e>0$ and for any $e\in R$ there are no positive $t,s\leq k$ with $sB<tb_e<sk$.

Positivity follows from the zero case. In the open interval (5) and (6) together give $tx=sy+1$ and $tz=sY$ for every other rare letter. Since $s<t$, if $2t\leq k$ we could double both indices and force $2tx=2sy+1$, impossible. Thus $2t>k$. Eliminating $s$ gives $Y=t(xY-zy)$. As $0<Y<k$, this requires $Y=t$ for every other rare letter. There are at least two, contradicting Lemma 3.

By (7), taking $(t,s)=(Y,z)$ shows that each off-diagonal entry satisfies $Bz=bY$ or $kz=bY$. Indeed $z>0$ when $b>0$. We call these the upper and lower equalities, respectively.

## 6   Classification when there are at least three rare letters

Assume $|R|\geq3$. For fixed $b=b_e$, equations $Bm=bu$ and $kh=bv$ with $0<u<B$ and $0<v<k$ cannot coexist. Replace $(u,m)$ by $(B-u,b-m)$ if needed, and $(v,h)$ by $(k-v,b-h)$, so that $2u\leq B$, $2v\leq k$. Both numerators remain positive. Now $t=u+v\leq k$ and $s=m+h$ satisfy

$$ sB=mB+hB<tb=mB+hk<mk+hk=sk. $$

Since $b\leq B$ the first inequality gives $s<t$. This contradicts Lemma 4.

In every nonflat row, all off-diagonal entries with $Y<B$ obey the lower equality. Indeed an upper equality for such an entry excludes every lower equality by the preceding paragraph. Also $Bx=by+1$ would imply $B\mid Y$ by multiplying by $Y$ and using $Bz=bY$. Thus (7) forces $Bx=by$, giving flatness.

Consider a nonflat row with $y<B$. The equality $Bx=by$ would itself exclude all lower equalities and imply flatness. Hence $Bx=by+1$. There is at least one other letter with $Y<B$ by Lemma 3. Since $kz=bY$ and $z>0$, we have $b\geq2$. Put $a=B-y$ and $v=b-x$. Then

$$ ab=vB+1,\qquad v\geq1. $$

Indeed $a\geq1$ and $b\geq2$. If $v\geq2$ then $(t,s)=(a,v)$ contradicts Lemma 4. Thus $v=1$, $ab=k$, $2a\leq k$, and $az=Y$ whenever $Y<B$.

There is at most one such row. If two existed, with parameters $a,A$, compare them at $2a,2A$. The first has own count $2ax-1=2y+1$ while the other has $2AZ=2y$ in that coordinate. The second has the strict advantage in its own coordinate. This violates (2). Together with uniqueness of the flat row and uniqueness of a letter with $y=B$, this gives $|R|\leq3$.

## 7   The sharp total shortfall

**Lemma 5.** Under the assumptions of Section 3,

$$ k|R|\leq \sum_{e\in R}y_e+\tau+1. \qquad (8) $$

First suppose $\tau=B$ and there are at least two rare letters. If $0<b_e<B$, put $b=b_e$ and $d=M_e(N)$. Compare $e$ at $B$ with $N$ at $b$. The $r$-counts are $Bb<bk$, so $Bd\leq bB-1$ and $d\leq b-1$. Then $kd<bB-1$ since $b<B$. Comparing $e$ at $k$ to $N$ at $b$ in column $N$, and using (5), forces

$$ kx=by+1,\qquad kz=bY. $$

Thus $k\mid Y$ by elimination of $b$, impossible. Every rare row has $b_e=0$ or $B$. By Section 4 there is at most one of each, with the former contributing $y_e=B$ and the latter at least one. This proves (8) for $\tau=B$. With at most one rare letter, $\tau\geq B$ alone suffices.

Now suppose $\tau\geq k$. For two rare letters apply Lemma 3. If there are three, Section 6 forces a nonflat row $F$ with $y_F=B$, a nonflat row $e$ with $y_e=B-a$, and a flat row $T$ with $y_T<B$. Row $e$ gives $a\mid y_T$. Row $F$ gives both $k\mid b_F y_e$ and $k\mid b_F y_T$. If $y_T=a$, adding gives $k\mid b_F B$, impossible since $0<b_F<k$ and $B=k-1$. Hence $y_T\geq a+1$. The three entries sum to at least $2B+1=2k-1$, proving (8).

Every remaining nonterminal letter contributes at least $k$. Adding these contributions to (8) gives

$$ p_N\geq\sum_x y_x\geq kn-k-1. $$

Since $|w|\geq kp_N-1$, this proves the lower bound in (1).

## 8   A construction with prescribed completions

Fix $k\geq4$ and $n\geq3$. Again $B=k-1$. We specify the reversed word $V$. Concatenate $k$ layers indexed by $d=0,\ldots,B$. In each layer write $F_d$ followed by $H_d(n)$, where products of words run from left to right in increasing order, and empty products are empty words.

$$ F_d=1^B\left(\prod_{j=3}^{n-1}j^{B-d}\right)n^{B-d-[d=0]}, $$

$$ H_d(i)=\prod_{j=3}^{i}\left(j^d\,(j-1)\right),\qquad 2\leq i\leq n. $$

Here $[P]$ is one for true $P$ and zero otherwise. The letter $j-1$ is written once per factor, including when $d=0$. This rearranges letters within layers relative to [1] and permits a direct argument with counts modulo $k$.

For $i\geq2$ put $p_i=B(n-1)+i-2$ and define vectors

$$ L(x)=B[x=1]+[x=2]+B[3\leq x<n]+(B-1)[x=n], $$

$$ L_i(x)=L(x)+[3\leq x\leq i]. $$

Let $V_{d,i}$ end just after $F_dH_d(i)$, including all earlier layers. Its count vector satisfies

$$ |V_{d,i}|_x+[i=x]=(d+1)L_i(x). \qquad (9) $$

For $d=0,i=2$ this follows by counting $F_0$. For fixed $d$, adjoining $j^d(j-1)$ and changing the correction from $j-1$ to $j$ adds $d+1$ at $j$. From $(d,n)$ to $(d+1,2)$ use $|F_{d+1}|_x+(d+1)[3\leq x\leq n]+[2=x]=L(x)+[n=x]$.

Summing (9) gives $|V_{d,i}|+1=(d+1)p_i$. Consecutive differences give $k$ blocks with vector $L_i$ in $iV$. For $i=1$ use the initial $1^B$ of $V$ with width one. All letters occur, and $|V|=kp_n-1=k^2(n-1)-k-1$.

## 9   Excluding all internal powers

Call a factor divisible if all its letter counts are multiples of $k$. We show that every divisible factor of $V$ is empty. This implies the stronger prefix assertion of the abstract, since subtracting two equal residue vectors produces a divisible factor. Every abelian $k$-th power would be such a nonempty factor.

Each layer contains a single $2$. Before it lies $F_d3^d$, with all counts at most $B$. After it lies the product of $j^d(j-1)$ for $4\leq j\leq n$. This product has no nonempty divisible factor. For any remaining product starting at $j$, the letter $j-1$ occurs once. A divisible factor must avoid it, hence lies in $j^d$ or in the product starting at $j+1$. Induction proves the assertion, including the empty product.

**Avoiding 2.** A factor avoiding $2$ lies inside one layer or crosses a single boundary. In a crossing, its left part is after the preceding $2$, with no $1$, and its right part lies before the next $2$, with at most $B$ copies of $1$. As the next layer starts with $1$, a divisible factor cannot cross. The two within-layer cases were just excluded.

**Containing 2.** A divisible factor touching $2$ must contain all $k$ copies. Write $V=L'UR'$ with $U$ the factor. By (9) at $(B,n)$, the counts outside $U$ are divisible by $k$ for every letter below $n$. The suffix $R'$ lies after the last $2$ and contains no $1$. The prefix $L'$ lies before the first $2$ and contains at most $B$ ones. It must contain zero, so $L'$ is empty.

The suffix $R'$ is now a suffix of the product starting at $j=4$ in the last layer. Its count of $3$ is divisible by $k$ and at most one, so it lies after the singleton $3$ if that factor exists. Repeat with each $j-1<n$ to obtain $R'$ empty. But $V$ has count $kB-1$ at $n$, a contradiction. Reversing $V$ therefore gives a crucial word. This completes Theorem 1.

## 10   Formal statement and verification

The development uses lists of natural numbers. The predicate `Minimum.Crucial` checks exactly which letters occur, excludes every run at every start with positive block width, and requires a run ending at the last position of each right extension. The theorem `run_iff_permutations` identifies the count definition with permutations of equal-length blocks. The lemmas `free_forward` and `completion_forward` justify the changes of orientation.

The predicate `Attained` combines an explicit witness with a universal lower bound. The theorem `Minimum.explicit_minimum` proves it for $k\geq4$, $100k^2\leq n$. The final theorem chooses the cutoff after fixing $k$, as required by [1] and the fixed-$k$ interpretation of [2].

| Part | Lean sources |
|---|---|
| Prefix comparisons | `Words`, `Lower`, `Profile`, `Density` |
| Two ordinary letters | `Anchor`, `Projection`, `Width` |
| Rare multiplicities | `Sheet`, `Pairs`, `Interior`, `Small`, `Deficit` |
| Construction | `Ramp`, `Grid`, `Completion` |
| Exclusion and theorem | `Cut`, `Safe`, `AllMarkers`, `Minimum` |

The [supplementary script](../scripts/check.py) provides a finite test of 242 words and 3,267 extensions. For instance, at $k=n=4$ the forward word has successive parts

$$ 34442333111\quad 34423343111\quad 34234433111\quad 3244333111. $$

The widths are $1,9,10,11$. This example illustrates the upper bound outside the sufficient range for the minimum.

### References

[1] A. Glen, B. V. Halldórsson and S. Kitaev. [Crucial abelian k-power-free words](https://dmtcs.episciences.org/articles/513/download#page=12). Discrete Mathematics & Theoretical Computer Science 12(5) (2010), 83–96. [DOI 10.46298/dmtcs.513](https://doi.org/10.46298/dmtcs.513).

[2] S. Avgustinovich, A. Glen, B. V. Halldórsson and S. Kitaev. [On shortest crucial words avoiding abelian powers](https://bioinformatics.ru.is/papers/DAM_CrucialWords.pdf#page=3). Discrete Applied Mathematics 158 (2010), 605–607. [DOI 10.1016/j.dam.2009.11.010](https://doi.org/10.1016/j.dam.2009.11.010).
