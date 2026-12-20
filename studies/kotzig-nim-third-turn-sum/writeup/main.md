# Winning openings in Kotzig’s Nim when two steps span a third of a circle

*Technical note accompanying the Lean formalization.*

**Result.** Consider clockwise moves of lengths $a,b$ on a circle of size $3(a+b)$, with no repeated destination. Divide both lengths by their greatest common divisor. If the sum of the quotients is even, either opening wins. If it is odd, an opening wins exactly when its quotient exceeds the other by one modulo three. This proves Tan and Ward’s Conjecture 4.17 and determines every outcome left outside its hypotheses. For odd sums we use three vertices per column. Repeatedly entering the middle of three consecutive columns forces progress to the last column or ends the game. The proof, including the classification of individual openings, is verified in Lean 4.

## 1. Statement

In Kotzig’s Nim the token starts at vertex zero, which is already marked. A turn moves the token clockwise by one of the two allowed distances. The destination must be unmarked and becomes marked. Moves may pass over marked vertices. A player unable to move loses [1, pp. 1–2]. Call a position P if the player to move loses under optimal play, and N otherwise.

**Theorem 1.** For positive integers $a,b$, put

$$g=\gcd(a,b),\quad A=a/g,\quad B=b/g,\quad c=A+B,\quad n=3gc.$$

The opening of length $a$ on the $n$-vertex circle wins if and only if

$$c\equiv0\pmod{2}\qquad\text{or}\qquad A-B\equiv1\pmod{3}. \qquad (1)$$

Interchanging $a$ and $b$ gives the criterion for the other opening. Thus the initial position is P precisely when $c$ is odd and $A\equiv B\pmod{3}$. Tan and Ward [1, Conjecture 4.17] assume $b=a+d$ with $d\not\equiv0\pmod{3}$. A P-position would imply $3\mid(B-A)$ and hence $3\mid d$, which proves their conjecture. No assumption of coprimality on the original distances is required.

## 2. Three vertices in each column

Set $C=gc=a+b$. All play takes place among the multiples of $g$. Use rows $r$ in the residues modulo three. The following coordinates and their reflections live in the original circle modulo $3C$.

$$F(i,r)=i(a+C)-rC,\qquad H(i,r)=i(b+C)-rC. \qquad (2)$$

Each of $F,H$ labels the reachable ambient set bijectively for $0\leq i<c$. Indeed reducing $F(i,r)=F(j,t)$ modulo $C$ yields $iA\equiv jA\pmod{c}$. As $A$ and $c$ are coprime, $i=j$, then $r=t$. The proof for $H$ uses $B$.

**Lemma 2.** The two moves from $F(i,r)$ have destinations $F(i+1,r+1)$ and $F(i-1,r+1)$, respectively. Put $w=A-B$ in the row group. At the end of a full sequence of columns we have

$$F(c,r)=F(0,r+w),\qquad H(c-i,r)=F(i,r-w). \qquad (3)$$

**Proof.** In (2), increasing both indices by one adds $a$. Decreasing the column and increasing the row adds $-a-2C$, equal to $b$ modulo $3C$. The term $c(a+C)$ equals $(A+c)C$. Since $A+c\equiv-w\pmod{3}$ this gives the first identity in (3). The increments $a+C$ and $b+C$ sum to $3C$, giving the second. The reflected coordinates have shift $-w$ and interchange the two distances.

**Even sum.** If $c$ is even, both $A$ and $B$ are odd. Each move exchanges the two residue classes $0,g$ modulo $2g$ visited by the game. The first player can always choose $a$. Indeed all previous landings of that player are obtained by adding $a$ to previously visited vertices of class zero. Every new vertex of class zero has a fresh image under this injective translation, and that image belongs to the other class. The game ends in a win for the first player. This is the parity argument for Modular Nim [2]. It also applies with $b$ in place of $a$.

## 3. Traversing an interval of columns

Assume from now on that $c$ is odd, so $c\geq3$. The following argument works in either coordinate system. Labels $0,\ldots,c$ are allowed, with the last column read by (3). Rows are always computed modulo three.

Suppose the token is at $(i,r)$, the three vertices of column $i+1$ are fresh, and $i+2\leq c$. Play into the middle column whenever it is our turn. The possible responses follow this table.

| Our landing | Opponent’s left exit | Opponent’s right exit |
|---|---|---|
| $(i+1,r+1)$ | $(i,r+2)$ | $(i+2,r+2)$ |
| $(i+1,r)$ | $(i,r+1)$ | $(i+2,r+1)$ |
| $(i+1,r+2)$ | $(i,r)$ | $(i+2,r)$ |

The first two replies, if made, each allow the next prescribed landing. The three middle vertices are distinct. The last left exit is the starting vertex, already marked. Thus either the opponent runs out of moves or we regain the move at $(i+2,r)$. All altered columns lie between $i$ and $i+2$. A further useful fact follows from the first line. If $(i,r+2)$ was marked at entry, then $(i+2,r+2)$ must be marked upon successful traversal.

**Lemma 3.** Let $i<R\leq c$ with $R-i$ even. Suppose all columns strictly between $i$ and $R$ are fresh and $(R,r)$ is marked. The player to move at $(i,r)$ wins.

**Proof.** Use the table successively with middle columns $i+1,i+3,\ldots,R-1$. Each is untouched on first use. The last right exit would be $(R,r)$, which is impossible. Only the intermediate odd-offset columns are needed for the prescribed moves. Premature termination always occurs on the opponent’s turn.

When applying this lemma to an opponent’s proposed landing at the initial point, the zero-length case is harmless. If $i=R$ and the endpoint was already marked, that landing itself was illegal.

## 4. The opening when the shift is nonzero

We examine the move of length $a$, reaching $F(1,1)$. The other opening follows by exchanging the coordinates. A pair of indices stands for the corresponding vertex under $F$ unless we explicitly use $H$.

**First case.** Suppose $w=2$. At $(1,1)$ it is the second player’s turn. The endpoint $F(c,1)=F(0,0)$ is marked. All columns strictly between 1 and $c$ are fresh, and $c-1$ is even. By Lemma 3 the second player wins. Hence this opening loses.

**Second case.** Suppose $w=1$. After the first player reaches $(1,1)$, the second player has two possible directions.

If the reply is $(0,2)$, view it as $H(0,2)$. Equation (3) gives $H(c-1,2)=F(1,1)$, already visited. The original starting point also lies in column zero. This leaves the interior of the reflected interval fresh. Lemma 3 with endpoints $0,c-1$ gives a win for the first player.

If the reply is $(2,2)$, it is the first right exit in the table of Section 3 with $i=r=0$. The first player now completes that table, returning to column one twice. After this traversal, unless the game has ended, the token is at $(2,0)$. Three properties hold.

The vertex $(0,2)$ is still fresh, since the first exit was to the right and the later exits use different rows. The vertex $(1,0)$ is marked. The current column has its row two marked, by the stipulated first reply.

Repeat the traversal up to column $c-1$. It preserves the first two properties, and the observation after the table propagates the third. At $(c-1,0)$ the first player moves to

$$F(c,1)=F(0,2).$$

The only possible targets from here are $F(c-1,2)$ and $F(1,0)$, both marked. Thus the first player wins against either reply. When $c=3$, the first traversal already reaches the last column, so this argument requires no extra interior columns.

## 5. Equal reduced residues

Suppose $w=0$. The second player wins against the opening $a$ by repeating it. The token then occupies $(2,2)$, and $(0,0),(1,1)$ are marked. Equation (3) now identifies column $c$ with column zero without any change in row. We detail all subsequent choices of the first player.

If the next move goes to $(3,0)$, apply Lemma 3 on the interval from 3 to $c$ with endpoint $(c,0)=(0,0)$. The intervening columns are fresh. If the move instead goes to $(1,0)$, the second player goes to $(0,1)$, which is fresh. Two destinations are now possible.

**The reflected destination.** The first player may go to $H(1,2)$. The second player then uses the reflected interval from 1 to $c-2$ in row two. Its endpoint $H(c-2,2)=F(2,2)$ was marked on the second move. Its interior corresponds to original columns strictly between 2 and $c-1$, so Lemma 3 applies.

**The forward destination.** If the first player goes to $(1,2)$, the second player takes $(2,0)$. The first player cannot return to $(1,1)$, the opening vertex. The remaining target is $(3,1)$. The second player can now traverse from 3 to $c$ in row one since $(c,1)=(0,1)$ was just marked and the interior is fresh.

Each use of Lemma 3 has even interval length $c-3$. When $c=3$ the proposed landing already hits a marked endpoint. This finishes the zero-shift case. Together with Sections 2 and 4, it proves Theorem 1.

## 6. Examples

| Distances | Circle size | Winning openings |
|---|---|---|
| $1,4$ | $15$ | None |
| $2,3$ | $15$ | $3$ |
| $3,6$ | $27$ | $6$ |
| $1,3$ | $12$ | Both |

Multiplication by three can erase the residue distinction before reduction. The third example illustrates why (1) uses the reduced distances.

## 7. Verification and scope

The Lean formalization represents the circle by `ZMod n` and the unused vertices by a finite set. The proposition `P E x s` means that every outgoing edge from $x$ with destination in $s$ reaches a position failing P after that destination is erased. Recursion terminates by the cardinality of $s$. In particular, the empty set of legal moves gives P. The initial state excludes zero from $s$ before play starts.

`ThirdTurn.circuit` checks (2), the end identifications and the two moves in each orientation. `ThirdTurn.three` formalizes the table with a continuation for the last right exit. `ThirdTurn.march` handles marked endpoints and `ThirdTurn.protect` carries the three properties in the positive-shift case. The proof treats boundary coincidences at $c=3$ through the feasibility check on a proposed landing.

**Verified statements.** `ThirdTurn.openings` is (1). The theorem `ThirdTurn.classification` gives the full P-position criterion at the start, and `ThirdTurn.conjecture417` gives the original implication for all $a>0$ and $d$ not divisible by three. The symmetric statement for any two positive distances of distinct residues is `ThirdTurn.distinct`.

A separate check by direct recursion on labelled circles tested all 105 ordered positive pairs with sum at most fifteen, then forty scaled examples. Both opening decisions agreed in every case. These tests are independent of the formal argument.

The theorem concerns a varying move set and a circle length tied to the sum. The periodicity of outcomes when the distances are fixed [3] does not give the criterion (1).

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### References

[1] X. L. Tan and M. D. Ward. [On Kotzig’s Nim](https://math.colgate.edu/~integers/og6/og6.pdf#page=25). INTEGERS 14 (2014), #G06, 1–27. Conjecture 4.17, p. 25.

[2] A. S. Fraenkel, A. Jaffray, A. Kotzig and G. Sabidussi. Modular nim. Theoretical Computer Science 143 (1995), 319–333.

[3] K. Liang. [A Finite Automaton Approach to Combinatorial Games](https://arxiv.org/pdf/2608.13273#page=30). arXiv:2608.13273, Section 4, 2026.
