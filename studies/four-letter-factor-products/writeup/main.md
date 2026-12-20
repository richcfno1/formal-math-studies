# The repetition threshold for products of factors on four letters

> Technical note for the Lean formalization. The main statement is [`Products.journal`](../lean/Products.lean). This study has not undergone journal peer review.

**Result.** We prove that the repetition threshold for products of $i$ factors of infinite words over four letters is $i+1/2$ for every $i\geq2$. One infinite word attains all these bounds simultaneously. It is a $76$-uniform image of a fixed point on seven letters. The proof turns an excessive repetition into a chain of overlapping windows whose occurrences in the word may be arbitrarily far apart. Two successive decoding arguments exclude such chains. For the lower bound we give a certificate requiring only the first nineteen letters. Both bounds have been verified in Lean 4.

## 1   Arbitrary products of factors

For an infinite word $w$, select any list of $i$ finite contiguous factors. They may overlap, repeat, and appear in any order. A repetition of period $p>0$ and length $n\geq p$ in their concatenation is an interval in which letters at distance $p$ agree. Its exponent is $n/p$. A period need not be minimal. Including exponent one is harmless.

Write $\mathrm{pexp}_i(w)$ for the supremum over all products and all their intervals. The threshold $\mathrm{RT}_i(k)$ is the infimum of this quantity over words on $k$ letters. Mousavi and Shallit [1] introduced this question. Fleischmann, Ochem and Reshadi [2] determined the ternary thresholds and proposed the following equality for four letters.

**Theorem 1.** For every integer $i\geq2$,

$$ \mathrm{RT}_i(4)=i+\frac{1}{2}. \qquad (1) $$

The same word works for every $i$. Conversely, in every infinite word a product of exactly $i$ nonempty factors has exponent at least $i+1/2$ even when one takes the whole product. These two statements give an attained minimum.

## 2   Passing from products to consecutive rotations

Fix $p>0$. A **chain** of order $m$ consists of starting positions $s_0,\ldots,s_m$ in $w$. At each start the two ends of the length-$(p+1)$ window are equal. The windows overlap consistently in their proposed order. Precisely, for all admissible indices,

$$ w[s_j]=w[s_j+p], $$

$$ w[s_j+d+t]=w[s_{j+d}+t]\quad(j+d\leq m,\ d+t\leq p). \qquad (2) $$

All positions are zero-based. Such windows are consecutive length-$(p+1)$ windows of one periodic string, each found somewhere in $w$. There is no requirement that $s_j$ and $s_{j+1}$ be adjacent.

**Lemma 2.** Suppose an interval of length $n$ and period $p$ in a product of $i$ factors satisfies $n>ip+r$ for some integer $r\geq0$. Its length-$(p+1)$ window at offset $r$ occurs in $w$.

**Proof.** Trim the product to this interval, retaining empty pieces if necessary. If the first piece has length at least $r+p+1$, the window lies in that piece. Otherwise let its length be $u\leq r+p$. There must be another piece. The remaining length and the new offset satisfy

$$ n-u>(i-1)p+(r+p-u). \qquad (3) $$

By induction on the number of pieces, the window at offset $r+p-u$ of the remaining interval occurs in $w$. Measured in the original interval its offset is $r+p$. Periodicity identifies it with the desired window. The case of zero pieces is impossible.

**Corollary 3.** If $n/p>i+1/2$, apply Lemma 2 at each offset from $0$ to $\lfloor p/2\rfloor$. These occurrences satisfy (2). Thus it suffices to exclude chains of order $\lfloor p/2\rfloor$ in a single four-letter word. This reduction eliminates the number of factors from the construction.

## 3   The word

Let $\varphi$ be the two-uniform substitution on $\{0,\ldots,6\}$ given, in order of its arguments, by

$$ 01,\quad24,\quad36,\quad13,\quad50,\quad62,\quad45. $$

Its first image starts with zero, so $u=\varphi^\omega(0)$ is defined. Its initial letters are `0124365013456201`. The set of adjacent pairs of $u$ is contained in

$$ 01,\ 02,\ 06,\ 12,\ 13,\ 14,\ 20,\ 21,\ 24,\ 34,\ 35,\ 36, $$

$$ 41,\ 43,\ 45,\ 50,\ 53,\ 56,\ 60,\ 62,\ 65. \qquad (4) $$

Indeed, the list includes every internal pair in an image. For each listed pair $ab$, the last letter of $\varphi(a)$ followed by the first of $\varphi(b)$ is again listed. Induction on position proves the assertion.

Set $w=\psi(u)$ using the following code. Concatenate the two entries of a row to obtain the $76$ letters of $\psi(j)$.

| $j$ | Positions 0 to 37 | Positions 38 to 75 |
| --- | --- | --- |
| $0$ | `32123130203132120103012320102313210203` | `01232013212010231030213010203132103201` |
| $1$ | `32120102313210203012310320102031321201` | `03021301232010231301230213010232103201` |
| $2$ | `32123130203132123201023132102030123201` | `32103021301020301230212031301023103201` |
| $3$ | `32120103012320102313020313212010302130` | `10232013210301232010231321020301230201` |
| $4$ | `32120103021301231032010203132120103012` | `32013210302130123201020313210301230201` |
| $5$ | `32120103021301023210301232010231301231` | `03201020313212010231030212030123103201` |
| $6$ | `32120103012320132103021301231032010203` | `13212320102313012302013212030123103201` |

**Two bounds to prove.** In $u$ we will exclude order $\lfloor(p-1)/2\rfloor$, which rules out even a chain with exactly $p/2$ windows when $p$ is even. In $w$ we exclude order $\lfloor p/2\rfloor$. The distinction buys room for the final decoding, where the code symbols near either end of a block need not determine its letter.

## 4   Decoding a chain

Let $v=f(z)$ for a uniform code of width $q$. A position has phase equal to its residue modulo $q$. Suppose equal factors of length $H$ in $v$ always have the same phase. For a chain of period $p$ and order $m$ assume

$$ H\leq m+1,\qquad m+H\leq p+1,\qquad m\leq p. \qquad (5) $$

The overlap with the initial window has length at least $H$. Thus $s_i$ has the phase of $s_0+i$. Also the first $H$ letters at $s_0$ agree with those at $s_m+p-m$ by (2) and the endpoint equalities. Comparing phases gives $q\mid p$. Put $P=p/q$.

**Lemma 4.** Let $0\leq a\leq b<q$. Suppose that any of the following three inclusive subintervals of $f(c)$ determines $c$ uniquely,

$$ [0,a],\qquad [b,q-1],\qquad [a,b]. \qquad (6) $$

Choose $r,N\geq0$ with $s_r$ of phase $a$, $N<P$ and $r+Nq+b-a\leq m$. Then the positions $\lfloor s_{r+jq}/q\rfloor$ for $0\leq j\leq N$ form a chain of period $P$ and order $N$ in $z$.

**Proof.** Compare windows whose indices differ by $dq+e$, with first phase $a$, $d<P$ and $0\leq e\leq b-a$. The second phase is $a+e$. Align their source blocks in the overlap prescribed by (2). Block $d$ in the first window and block zero in the second agree on the suffix starting at $b$. For $1\leq t\leq P-d$, blocks $d+t$ and $t$ agree on the prefix through $a$. Hence those source letters agree by (6). With $e=0$ this gives all the required overlaps.

At each selected index also compare with the window $e$ steps later for every $0\leq e\leq b-a$, taking $d=0$. The first and last source letters persist throughout these comparisons. The endpoint equalities in the target windows show that the images of these two letters agree at each position from $a$ to $b$. The third interval of (6) gives equality of the letters, completing the proof.

## 5   Two applications of the decoding lemma

The finite tests in Section 6 establish the following synchronization lengths and short-period exclusions. The excluded order in each case is as specified in Section 3.

| Word | Length $H$ | Periods checked |
| --- | --- | --- |
| $u=\varphi(u)$ | $4$ | $1$ through $7$ |
| $w=\psi(u)$ | $30$ | $1$ through $57$ |

**The source word.** Suppose $p$ is the least positive period admitting a chain in $u$ of order $m=\lfloor(p-1)/2\rfloor$. We have $p\geq8$, so (5) holds. It follows that $p=2P$ and $m=P-1$. Both columns of $\varphi$ are permutations. Thus (6) holds with $a=b$ equal to the phase of $s_0$. Apply Lemma 4 with $r=0$ and $N=\lfloor(P-1)/2\rfloor$. The length requirement reduces to $2N\leq P-1$. The resulting chain at period $P$ contradicts minimality.

**The four-letter word.** Suppose there is a chain in $w$ of order $m=\lfloor p/2\rfloor$. Now $p\geq58$, and (5) gives $p=76P$. Direct comparison of the seven images in Section 3 verifies (6) for the three choices

$$ [a,b]=[16,18],\quad [32,34],\quad [58,60]. $$

From any initial phase one reaches one of $16,32,58$ in at most $36$ forward steps modulo $76$. Thus for the resulting $r$ and $N=\lfloor(P-1)/2\rfloor$ we have

$$ r+76N+b-a\leq36+38(P-1)+2=38P=m. $$

Lemma 4 gives a forbidden chain in $u$. This contradiction and Corollary 3 prove the upper bound simultaneously for every product size.

The two extra steps needed to read each three-letter marker account for the additive term $2$ in the length estimate. The choice of an even code width lets us use the same inequality for both parities of $P$.

## 6   Short periods and synchronization

Here is a finite procedure to reproduce the two tests needed in Section 5. For $u$ use the double blocks $\varphi^3(ab)$ with $ab$ from (4), of length $16$. For $w$ use $\psi(ab)$, of length $152$. Write $Q=8$ and $76$, respectively, for the half-lengths. Take every start from $0$ through $Q-1$ in each double block. These data cover every actual length-$(Q+1)$ window.

**Synchronization.** Record the length-$H$ factor and the starting position modulo the substitution width, respectively $2$ and $76$. There are $56$ and $739$ distinct length-$H$ factors in the two tables. Each factor gives a unique residue. The check in `Finite.syncOfCheck` uses a table indexed by a packed integer reduced modulo $165$ and $27820$, respectively. Every entry used is checked against its required residue.

**Exclusions.** Fix one of the short periods $p$ and its proposed order $m$. At the specified starts collect the length-$(p+1)$ factors with equal first and last letters. Pack their letters as digits in base $B$, least significant first, using $B=8$ for $u$ and $B=4$ for $w$. Call the resulting set $E$. Given such a code $z$, its successor in any chain must be

$$ R(z)=\lfloor z/B\rfloor+B^p(\lfloor z/B\rfloor\bmod B). $$

This drops the first letter and repeats the new first letter at the end. For each $z\in E$ at least one of $R(z),\ldots,R^m(z)$ must be absent. For $m=0$ the check requires $E$ empty.

These tests succeed in every row. To shorten the certificate, `Finite.excluded` allows $E$ to be enlarged to all codes having a marked residue in a finite bit table. Lean first checks that every required code has a marked residue. It then checks for a missing residue within the allowed number of steps, starting from each actual code. Any collision between codes in this table can only make the exclusion harder to certify.

## 7   A finite lower bound and the exact threshold

We give a separate proof of the lower bound attributed in [2] to [1]. For every prefix of length nineteen the following finite search produces two nonempty factors of lengths $l,r$, starting at $x,y$, and a period $p\leq l$ for their product with $2(l+r)\geq5p$.

**Search rule.** At a current prefix try periods $1\leq p\leq10$. Put $h=\lceil p/2\rceil$ and try $0\leq t\leq h$. Look for a factor of length $p+t$ that is a prefix of repetitions of its first $p$ letters $A$. Search the same prefix for a factor of length $p+h-t$ obtained by taking that many letters of the repeated left rotation of $A$ through $t$ positions. If found, the product has length $2p+h$ and period $p$. Otherwise extend the prefix in all four ways and repeat.

The certificate contains $4601$ branching nodes and $13804$ leaves. Its maximum depth is nineteen. At every leaf the checker verifies containment, the period equations, the length inequality and positivity directly. The branching rule accounts for all four letters with no symmetry assumption. Thus every infinite word has the required two factors.

Prepend the first $p$ letters of the first piece, themselves a factor of the word. This preserves period $p$ and increases the exponent by one. Repeating the operation $i-2$ times proves the lower bound and completes Theorem 1.

**Verification.** `Products.journal` states both inequalities with the denominator cleared. `Products.simultaneous` identifies one witness for every $i\geq2$. The scripts in [scripts](../scripts/) regenerate the certificate data in memory and compare them with the Lean sources. The kernel checks the finite conditions.

### References

[1] H. Mousavi and J. Shallit. [Repetition avoidance in circular factors](https://doi.org/10.1007/978-3-642-38771-5_34). DLT 2013, 384–395.

[2] P. Fleischmann, P. Ochem and K. Reshadi. [Repetition avoidance in products of factors](https://doi.org/10.1016/j.tcs.2019.04.013). Theoretical Computer Science 791 (2019), 123–126. [Definitions](https://www.lirmm.fr/~ochem/morphisms/ipieces.pdf#page=2) and [the concluding conjecture](https://www.lirmm.fr/~ochem/morphisms/ipieces.pdf#page=7).
