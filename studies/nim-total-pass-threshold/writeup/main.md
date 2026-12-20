# When does a single pass switch the losing nim-sum?

*Technical note accompanying the Lean formalization.*

**Result.** In Nim, suppose either player may use a shared pass when the total number of stones reaches or exceeds a prescribed cutoff. We prove Conjecture 1 of Miyadera and Manabe [1] and classify the cutoffs for every pile count. A single local test also gives a complete answer for arbitrary position-dependent pass rules, even if pile order matters and eligibility changes repeatedly along a play. The proofs are formalized in Lean 4.

## 1. The question and its exact range

Write $X=(x_1,\ldots,x_n)$ for a list of nonnegative pile sizes. Let $s(X)$ be their sum and $u(X)$ their bitwise exclusive or, called the nim-sum. A move decreases one pile by any positive amount, possibly to zero. If $p=1$ and $s(X)\geq m$, a player may instead change the shared flag to $p=0$, leaving the piles intact. Taking the last stone wins. Throughout the threshold problem $n,m\geq1$.

Definition 4.1 in [1] uses these unrestricted removals. The earlier sections of [1] study a distinct restriction on how many stones one can take. The conjecture on p. 15 concerns the following rule for a losing position, or P-position.

$$u(X)=\mathbf{1}\{p=1\ \mathrm{and}\ s(X)\geq m\}.\qquad (1)$$

**Theorem 1.** The rule (1) is correct for every position with $n$ piles exactly in the cases listed below. The test covers both flags and allows empty piles.

| Piles | Admissible positive cutoffs |
|---|---|
| $1$ | $m>1$ |
| $2$ | $m\equiv 0,3\pmod{4}$ |
| $3$ | $m\equiv 0\pmod{4}$ |
| $n\geq4$ | None |

The third row proves Conjecture 1 and gives its converse. Failure of (1) makes no assertion about the existence of other formulas, in particular for the ordinary single-pass game with $m=1$.

## 2. A criterion for arbitrary pass rules

Let $g$ be any predicate on the ordered lists of length $n$. A pass changes $p=1$ to $0$ exactly when $g(X)$ holds. Our original game has $g(X)$ given by $s(X)\geq m$. One can require $g$ to be false at the all-zero list to preserve the last-stone rule. The result below even allows a final pass there if $g$ says so, using the convention that a player with no move loses.

Call a state marked if $u(X)$ equals the indicator of $p=1$ and $g(X)$. Fix all piles except one and write $X(a)$ for the list with that coordinate equal to $a$. Let $b$ be the nim-sum of the fixed piles. On this line only $X(b)$ and $X(b\oplus1)$ can be marked, since the nim-sum is $a\oplus b$.

**Theorem 2.** The marked states coincide with the losing states for both flags if and only if every coordinate line satisfies

$$g(X(b))\ \Longleftrightarrow\ g(X(b\oplus1)).\qquad (2)$$

The two values $b$ and $b\oplus1$ are neighbors. The second is $b+1$ for even $b$ and $b-1$ for odd $b$. On the layer $p=1$, the truth values at the two points specify all marked points on this line.

| At $b$ | At $b\oplus1$ | Marked sizes |
|---|---|---|
| False | False | $b$ |
| True | True | $b\oplus1$ |
| False | True | Both |
| True | False | Neither |

**Necessity.** If both points are marked, the larger pile can be reduced to the smaller, giving a move between two purported losing states. Suppose neither point is marked. Let $S$ be the sum of the fixed piles and consider $X(A)$ with $A=S+2$ and $p=1$. A change to the distinguished coordinate stays on the same unmarked line.

If another coordinate changes, the nim-sum $c$ outside pile $A$ is at most the new sum of those piles, hence at most $S$. For $A\oplus c$ to be $0$ or $1$ we would need $A=c$ or $A=c\oplus1\leq S+1$. The same bound for the original fixed piles rules out a marked state after a pass. Thus the unmarked state has no marked move, contradicting the claim that all unmarked states win. This proves necessity.

## 3. Finding a winning move

**A reduction lemma.** For any $0\leq t<u(X)$ a single pile reduction can make the nim-sum $t$. In the highest bit where $t$ and $u(X)$ differ, $u(X)$ has a one. Choose a pile $a$ with a one there and replace it by

$$a'=a\oplus u(X)\oplus t.$$

Higher bits stay fixed and that bit falls to zero. The new nim-sum is $t$. We also used the elementary bound $a\oplus b\leq a+b$, since each common one contributes twice to the sum and nothing to the exclusive or.

**Sufficiency in Theorem 2.** Under (2), each line contains precisely one marked pile size at either fixed flag. For $p=0$ it is $b$. For $p=1$ the table gives the choice. In both cases the marked size $w$ satisfies $w\leq b+1$. A reduction between marked states is therefore impossible. A pass between them is also impossible, since the required nim-sum changes from one to zero while the piles remain fixed.

Consider an unmarked state. If $u(X)=0$, it must be eligible to pass and the pass reaches a marked state. Otherwise choose an ordinary reduction to nim-sum zero by the lemma. Its coordinate changes from $a$ to $b<a$. On this coordinate line we have

$$w\leq b+1\leq a,\qquad w\neq a.$$

The second relation holds because the starting state is unmarked. Hence setting the coordinate to $w$ gives a legal reduction to a marked state. The quantity $s(X)+p$ decreases strictly at every move. Induction now proves Theorem 2.

## 4. Two sums determine a total cutoff

For $g(X)$ given by $s(X)\geq m$, condition (2) can fail only when the two adjacent totals straddle the threshold. At the zero nim-sum point $X(b)$ this gives the following equivalent pair of requirements.

**Below.** Every zero nim-sum list of total $m-1$ has all entries odd.

**At.** Every zero nim-sum list of total $m$ has all entries even.

Indeed, crossing upward from $m-1$ occurs exactly at an even coordinate, and crossing downward from $m$ exactly at an odd coordinate. Every coordinate of every zero nim-sum list is tested on its own line.

## 5. Evaluation of the boundary conditions

A list with nim-sum zero has even sum, as can be seen in the lowest bit. The two requirements have disjoint roles according to the parity of the cutoff.

**One and two piles.** The only zero nim-sum singleton is $(0)$. It violates the lower condition only at $m=1$. The zero nim-sum pairs are $(a,a)$. For odd $m$ the lower condition requires $(m-1)/2$ odd, giving $m\equiv3\pmod{4}$. For even $m$ the upper condition requires $m/2$ even, giving $m\equiv0\pmod{4}$.

**Three piles.** If $m$ is odd put $a=(m-1)/2$. The tuple $(0,a,a)$ violates the lower condition. If $m\equiv2\pmod{4}$ put $a=m/2$. The same form now violates the upper condition. It remains to treat $4\mid m$.

For $x\oplus y\oplus z=0$ let $r$ count odd entries. Then $r$ is even. The number of ones in the next binary digit is also even, so

$$x+y+z\equiv r\pmod{4},\qquad 0\leq r\leq3.$$

A total divisible by four forces $r=0$. Total $m-1$ is impossible. This proves both conditions.

**Four or more piles.** If $m$ is odd, extend the three-pile lower obstruction by zeros. For any even $m\geq2$ put $a=m/2-1$. The list

$$(1,1,a,a,0,\ldots,0)$$

has total $m$ and nim-sum zero. Either initial one violates the upper condition. This completes Theorem 1.

**Example.** At cutoff four, $(1,1,1,1)$ has an odd coordinate at the upper boundary. On the first coordinate line its mark would be absent both at one and at zero. With the other three piles summing to three, the necessity proof supplies $(5,1,1,1)$ with the unused pass as an unmarked state having no marked move. This is a contradiction to the global rule. The argument does not assume the true outcome at that particular state.

## 6. A second class of thresholds

Suppose a pass rule depends arbitrarily on the ordered list

$$(\lfloor x_1/2\rfloor,\ldots,\lfloor x_n/2\rfloor).$$

It satisfies (2) automatically because toggling the last bit preserves each quotient. For instance, with at least two piles and a positive cutoff $m$, suppose a pass requires some pile to have size at least $m$. The indicator rule is then exact **if and only if** $m$ is even. Even $m$ reduces to the preceding observation by testing the halved piles against $m/2$. For odd $m$, use $(m-1,m-1,0,\ldots,0)$ and toggle the first coordinate to $m$, violating (2).

## 7. Formal checks and scope

The Lean development uses only the bundled standard library. The predicate `Cut` changes exactly one coordinate to any smaller natural number. The definition `Lost` recurses over legal moves, with a shared Boolean and rank $s(X)+p$. In the original game `gate` includes positivity of the total. For $m>0$ this follows from $s(X)\geq m$.

The statement `PassThreshold.conjecture_one` expands the journal's three cases, for every positive $k$, all $x,y,z\geq0$, both flags and $m=4k$. Page 2 of [1] distinguishes nonnegative integers from natural numbers. If one adds $k=0$ but keeps the last-stone convention, the empty unused-pass state loses, whereas (1) predicts a win. This is proved separately in `zero_cutoff`.

The formalization gives a direct boundary proof in `criterion`, with the classification in `classification`. It independently treats arbitrary ordered predicates in `arbitrary_gate` and proves the maximum version in `maximum_pile`. The arithmetic lemma `split_lt` uses induction on binary halves in place of choosing a highest bit. Finite checks also compared 1,860,432 threshold states and all 32,768 pass predicates supported on an ordered four-by-four box with the origin excluded.

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### References and scope of comparison

[1] R. Miyadera and H. Manabe. [Restricted Nim with a Pass](https://math.colgate.edu/~integers/xg3/xg3.pdf#page=15). INTEGERS 23 (2023), #G3, Definition 4.1 and Conjecture 1. [DOI](https://doi.org/10.5281/zenodo.8099804).

[2] H. Manabe, R. Miyadera and K. Suetsugu. [On the Sprague-Grundy values of games with a pass](https://arxiv.org/abs/2501.15786). For related component games and ordinary pass rules. Theorems 1–2 here concern P-positions only.
