# Kotzig’s Nim with one step forward or two steps back

*Technical note accompanying the Lean formalization.*

**Result.** On an $n$-cycle, players move a token one step clockwise or two steps counterclockwise without revisiting a vertex. We prove that the second player wins exactly for $n\equiv3,7,8\pmod{10}$. This completes the normal-play classification proposed by Tan and Ward and partially addressed by Arun. We determine every winning opening and the least eventual period. The proof uses two families of binary words whose outcomes have period five. We verify both the classification and the passage from numbered vertices to words in Lean 4.

## 1. Initial convention and results

Number the vertices $0,\ldots,n-1$ clockwise and mark vertex zero occupied before the first move. From $i$ a player chooses a step $d$ and moves to $(i+d)\bmod n$ if it is unvisited. The destination becomes marked immediately. A player with no move loses. Write $\Gamma(a,b;n)$ for this normal-play game with steps $a,b$. We call a position P if the player to move loses under optimal play.

**Theorem 1.** For every $n\geq3$ the following table lists all winning openings from zero in $\Gamma(1,n-2;n)$. The symbol $-2$ denotes the clockwise step $n-2$.

| $n\bmod 10$ | Winning openings |
|---|---|
| $3,7,8$ | None |
| $2$ | $+1$ |
| $0,1,4,5,9$ | $-2$ |
| $6$ | Both |

The outcome sequence has least eventual period ten. Its P-set gives Conjecture 4.20 of [1] by putting $n=m+2$ with $m>1$. Reflecting the ring gives $\Gamma(2,n-1;n)$, and $n=m+1$ with $m>2$ gives Conjecture 4.21. These are the same classification in different coordinates.

Arun [2] gives partial results for this pair of directions. Liang [3] proves a periodicity theorem for fixed finite move sets. Here one clockwise step size grows with $n$. We derive the exact classes directly.

## 2. Moving the origin with the token

List the other $n-1$ vertices in clockwise order from the token. Record a one at an available vertex and a zero at a marked vertex. The initial word is $1^{n-1}$. A step of size $d$ with $1\leq d<n$ is legal precisely when the word decomposes as $L1R$ with $|L|=d-1$. The new word is

$$L1R\ \longrightarrow\ R0L.\qquad (1)$$

Indeed, the vertices after the new token come first, then the token’s old location, then those before the chosen vertex. The count of ones drops by one. Thus we may use the recurrence that a word is P exactly when every legal successor is not P. The $+1$ option tests the first bit. The $-2$ option tests the penultimate bit, so the moves have forms

$$1B\ \longrightarrow\ B0,\qquad L1z\ \longrightarrow\ z0L.\qquad (2)$$

Write $P(w)$ for the truth value of a losing word. A first simplification is

$$P(1^k0^s)\ \Longleftrightarrow\ k\ \mathrm{is\ even},\qquad s\geq2.\qquad (3)$$

Here the penultimate zero prevents backward motion and the first player must start a run of exactly $k$ forward moves if $k>0$.

## 3. Two families with a free suffix

We study words $A1^k$. In both families the second bit and the last bit of $A$ are zero. No condition of reachability is required.

**Family I.** For $c\in\{0,1\}$ and $t\geq0$, the prefix $A$ starts with $c0$ and ends with $00(10)^t$. The starting and ending patterns may overlap. Let $F_c(t,k)$ denote the proposed truth value for $P(A1^k)$.

**Family II.** Here $A=(10)^{t+1}$ for $t\geq0$. Write $H(t,k)$ for the proposed truth value. The separate family matters because a forward move can shorten the entire alternating part.

The next theorem does not need any information about the interior of a prefix in Family I. In particular, two adjacent ones there are allowed.

## 4. The period-five table

**Theorem 2.** In each row, $P(A1^k)$ is true exactly for the displayed residues of $k$ modulo five.

| Family | Even $t$ | Odd $t$ |
|---|---|---|
| $F_0(t,k)$ | $0,1,2$ | $1,2,3$ |
| $F_1(t,k)$ | $1,2$ | $2,3$ |
| $H(t,k)$ | $1,2,3$ | $2$ |

**The empty suffix.** If $A$ starts with $10$, moving forward leaves a word beginning with zero and ending with two zeros. It is terminal. Thus $F_1(t,0)$ and $H(t,0)$ are false. If $A$ begins with zero, a final $10$ can be removed only by moving back. This prepends $00$. After exactly $t$ forced moves the word ends in $00$ and still starts with zero. Thus $F_0(t,0)$ holds exactly for even $t$.

**An available forward move.** Suppose $k>0$ and $A=10B$. A forward move leaves $0B1^k0$. The opponent's only reply is the backward step. The two moves together give

$$10B1^k\ \longrightarrow\ 0B1^k0\ \longrightarrow\ 000B1^{k-1}.\qquad (4)$$

In Family I the new prefix begins with zero and retains the suffix $00(10)^t$. The old first bit was one, so that suffix did not contain it. In Family II the new prefix is $000(10)^t$, again in Family I with the same parameter $t$. The forward option therefore fails to win exactly when $F_0(t,k-1)$ is true.

**An available backward move.** For $k=1$ it is forbidden by the last zero of $A$. For $k\geq2$ the result is $10A1^{k-2}$. For Family I the successor is of type $F_1(t,k-2)$, and for Family II it is of type $H(t+1,k-2)$.

Every option has now been accounted for. All recurrences for positive $k$ use strictly smaller suffix lengths.

## 5. Verification of the recurrence

Let $D(t,k)$ express that a backward move is unavailable or fails to win in Family I. Define $E(t,k)$ analogously for Family II. By the preceding move analysis, for $k\geq1$,

$$D(t,k)=(k=1)\ \vee\ \neg F_1(t,k-2),$$

$$E(t,k)=(k=1)\ \vee\ \neg H(t+1,k-2).$$

At $k=1$ we ignore the second disjunct. The truth values required at the current word are

$$F_0(t,k)=D(t,k),\qquad F_1(t,k)=D(t,k)\wedge F_0(t,k-1),$$

$$H(t,k)=E(t,k)\wedge F_0(t,k-1).\qquad (5)$$

For $k=1$ both $D$ and $E$ hold. In the two rows requiring $F_0(t,0)$ this leaves only even $t$, as in the table. For $k\geq2$ use induction on $k$. The entries below are sets of residues of $k$ for which each factor in (5) holds, obtained by shifting the induction table and taking complements where indicated.

| Factor | Even $t$ | Odd $t$ |
|---|---|---|
| $D(t,k)$ | $0,1,2$ | $1,2,3$ |
| $E(t,k)$ | $0,1,2,3$ | $1,2$ |
| $F_0(t,k-1)$ | $1,2,3$ | $2,3,4$ |

Taking intersections in (5) reproduces every row of Theorem 2. Thus the table determines the true outcome for each prefix in the stated families.

## 6. The two openings

Set $k=n-3$. From $1^{k+2}$ the backward move leaves $10\,1^k$, with outcome $H(0,k)$. The forward move leaves $1^{k+1}0$. This latter position has the forward option $1^k00$ from (3) and the backward option $00\,1^k$ with outcome $F_0(0,k)$. Thus the forward opening wins exactly when $k$ is odd and $k\bmod5$ lies in $\{3,4\}$. The backward opening wins exactly when $k\bmod5$ lies in $\{1,2,3\}$. Translation to $n$ gives Theorem 1.

## 7. Period and reflection

If a shift $d$ preserves the outcome for every sufficiently large $n$, it must translate the set $\{3,7,8\}$ modulo ten to itself. This set has exactly one ordered pair of consecutive residues, $(7,8)$. Any such translation fixes that pair and hence is zero modulo ten. Conversely the table is unchanged under adding ten. This proves the least-period claim, even after discarding an arbitrary finite initial segment.

Reflecting clockwise distances sends $d$ to $n-d$ and reverses the word. In (1), $R$ reversed has length $n-1-d$, exactly the number of symbols before the chosen one in the reversed word. Reversing both sides therefore sends a legal move to a legal move in the reflected game. The initial word is unchanged. The precise journal formulations are

$$\Gamma(1,m;2+m)\in\mathcal{P}\quad\Longleftrightarrow\quad m\bmod10\in\{1,5,6\},\qquad m>1,$$

$$\Gamma(2,m;1+m)\in\mathcal{P}\quad\Longleftrightarrow\quad m\bmod10\in\{2,6,7\},\qquad m>2.$$

## 8. Verification

In Lean the predicate `Gamma` uses numbered vertices and an explicit set of unused locations. `View.after` and `equivalent` prove the correspondence with (1). The auxiliary predicates `Fence` and `Ending` allow overlap of the prefix and suffix tests. Theorems `fence_rule` and `pure_rule` establish the full period-five table.

The final statements are `Kotzig.conjecture420` and `Kotzig.conjecture421`. Theorems `first_clockwise`, `first_back` and `periods` verify the openings and the least eventual period. A separate recursion on numbered vertices evaluated 116,957 states for $3\leq n\leq32$ before reflection and agreed with every opening in Theorem 1. Finite checks are independent of the proof.

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### References

[1] X. L. Tan and M. D. Ward. [On Kotzig’s Nim](https://math.colgate.edu/~integers/og6/og6.pdf#page=25). INTEGERS 14 (2014), #G06, pp. 1–2 and 25–26, Conjectures 4.20 and 4.21.

[2] S. Arun. [Geography, Kotzig’s Nim, and variants](https://doi.org/10.1016/j.tcs.2024.114957). Theoretical Computer Science 1023 (2025), 114957.

[3] K. Liang. [A Finite Automaton Approach to Combinatorial Games](https://arxiv.org/abs/2608.13273). Preprint (2026), Section 4.
