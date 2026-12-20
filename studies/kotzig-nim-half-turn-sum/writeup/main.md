# Winning openings in Kotzig’s Nim when two steps make a half-turn

*Technical note accompanying the Lean formalization.*

**Result.** On a cycle of length twice the sum of the two allowed steps, the first player always wins Kotzig’s Nim. We prove Tan and Ward’s Conjecture 4.11 and determine exactly which steps win on the first move. Dividing the steps by their gcd gives two coprime integers. If their sum is even, either step wins. For odd sum, its residue modulo four selects the parity of the unique winning reduced step. Pairing antipodal vertices leads to a two-row board on which we solve a family of positions by a four-term periodic recursion. The full proof is verified in Lean 4.

## 1. The game and result

Write $\Gamma(a,b;n)$ for normal play on the residues modulo $n$. The token starts at zero, already marked. At each turn the player moves clockwise by $a$ or $b$ to an unmarked vertex and marks it. Passing a marked vertex is allowed. A player unable to move loses. We use the initial convention of [1, p. 2]. Having the first player place the token on zero would reverse the outcome.

**Theorem 1.** Take positive integers $a,b$ and set

$$g=\gcd(a,b),\quad A=a/g,\quad B=b/g,\quad c=A+B,\quad n=2gc.$$

The following table gives all winning openings of $\Gamma(a,b;n)$.

| $c\bmod 4$ | Winning distances |
|---|---|
| $0,2$ | Either step |
| $1$ | The step with odd quotient by $g$ |
| $3$ | The step with even quotient by $g$ |

For odd $c$, the quotients have opposite parities. Thus at least one winning choice exists in every case, as conjectured in [1, p. 25]. Equal allowed distances give one distinct option covered by the first row. For example, $6,9$ on 30 vertices have quotients $2,3$ and only $9$ wins. With $6,15$ on 42 vertices, the quotients are $2,5$ and only $6$ wins.

## 2. Pairing for even sums

Call a position P if the player to move loses with optimal play, and N otherwise. Each legal move decreases the number of unused vertices by one. Hence the recursion is well founded. A position is P precisely when it has no move to P, including when it is terminal.

Suppose $c$ is even. Coprimality forces both $A$ and $B$ to be odd. Every reachable vertex is light or dark according as its residue modulo $2g$ is zero or $g$. Every move changes color. Pair each light vertex $x$ with the dark vertex $x+a$. These partners are distinct for distinct $x$.

Open with $a$. The token is now dark and every unused light vertex has an unused partner. Whenever the opponent moves to a light $x$, reply with $a$ to its partner. This move is legal and preserves the invariant because no other light vertex shares that partner. Finiteness forces the opponent to run out of moves first. Interchanging $a,b$ proves the other choice wins too. This includes the odd-step case noted by Tan and Ward [1, Remark 4.12] from [2].

## 3. The two rows for odd sums

Let $c$ be odd, so $c\geq3$. Put $h=a+b=gc$ and $w=A\bmod 2$. In the cyclic group of order $n$, the element $h$ is nonzero and satisfies $2h=0$. For origin $z$ define

$$F_z(i,d)=z+ia+dh,\qquad 0\leq i<c,\quad d\in\{0,1\}.\qquad (1)$$

These labels are distinct. Indeed, reducing an equality modulo $gc$ and cancelling $g$ gives $Ai\equiv Aj\pmod{c}$. Since $\gcd(A,c)=1$ the columns coincide, and $h\neq0$ distinguishes the rows.

Take $z=0$ and write $(i,d)$ for $F_0(i,d)$. Write $\bar d=1-d$, with $\oplus$ for addition modulo two. In the interior, the two moves, called forward and backward, are

$$+a:\ (i,d)\longrightarrow(i+1,d),\qquad +b:\ (i,d)\longrightarrow(i-1,\bar d).$$

Indeed $b=h-a$. Since $ca=Ah$, wrapping forward from the last column gives $(0,d\oplus w)$. Wrapping backward from column zero gives $(c-1,\overline{d\oplus w})$. These are all the options before deleting visited targets.

## 4. A family of positions at column i

Consider a token at $(i,d)$ with $3\leq i<c$. Assume that $(0,0)$ is marked and $(0,1)$ unused. The three vertices $(i,d),(i-1,d),(i-2,d)$ are marked, the other vertex in column $i$ is unused, and every later column is untouched. Call this a front. Let $p$ be true when $(i-1,\bar d)$ is unused, and put

$$\ell=c-1-i,\qquad t=d\oplus w.$$

**Lemma 2.** If both vertices of column one are marked, the following condition $T_\ell(t,p)$ characterizes P at the front. In each entry we give precisely the values of $t$ for which the position is P.

| $\ell\bmod 4$ | $p$ true | $p$ false |
|---|---|---|
| $0$ | $1$ | $0,1$ |
| $1$ | None | $0$ |
| $2$ | $0$ | $0,1$ |
| $3$ | None | $1$ |

**Proof at the last column.** Here $\ell=0$. The forward option goes to $(0,t)$. For $t=0$ this is blocked. For $t=1$ the opponent can go backward to $(i,\bar d)$, leaving the next player blocked by $(0,0)$ and $(i-1,d)$. The forward option can therefore never win, even without the hypothesis on column one.

The backward option exists exactly when $p$ holds. After moving to $(i-1,\bar d)$ the opponent must go forward to $(i,\bar d)$ because $(i-2,d)$ is marked. From this other vertex in the last column, the backward option is blocked by $(i-1,d)$. The forward destination is $(0,\bar t)$.

If $t=1$, this is blocked too. If $t=0$, the original player reaches $(0,1)$, where both possible exits lead to marked vertices. They are $(1,1)$ and $(i,d)$. Thus the initial backward option wins exactly when $p$ holds and $t=0$. This gives the first row.

## 5. Induction and a weaker boundary hypothesis

**Proof of Lemma 2 continued.** For $\ell>0$, moving forward gives another front at $(i+1,d)$ with $p'=1$ because $(i,\bar d)$ is still unused. The marked vertices at $(i,d)$ and $(i-1,d)$ are the two required predecessors. The value of $t$ is unchanged.

A backward move, available for $p=1$, starts the following three-move path.

$$(i,d)\longrightarrow(i-1,\bar d)\longrightarrow(i,\bar d)\longrightarrow(i+1,\bar d).$$

The last two moves are forced, since $(i-2,d)$ and then $(i-1,d)$ block the respective alternatives. The two intermediate vertices serve as the marked predecessors in the new front. The column ahead was untouched. This time $p'=0$, since $(i,d)$ was visited, and the new row changes $t$ to $\bar t$. Both paths preserve the condition on column one.

Each option therefore passes the move to the opponent at a front with one fewer column ahead. For a backward move there are two intervening forced moves, which leave this change of turn intact. The P condition is

$$T_\ell(t,p)=\neg T_{\ell-1}(t,1)\ \wedge\ (\neg p\ \vee\ \neg T_{\ell-1}(\bar t,0)).\qquad (2)$$

Starting with row zero this gives rows one, two and three in order, and from row three gives row zero again. This proves Lemma 2 for every front satisfying its hypotheses.

**Lemma 3.** Drop the condition on column one. If $p$ is the parity of $\ell$, the front is P exactly when $\ell$ is even.

**Proof.** When $\ell=0$ the backward move is absent and the forward move cannot win, by the first part of the boundary argument. For positive even $\ell$, the sole option goes forward to odd $\ell-1$ with $p'=1$. By induction this is N. For odd $\ell$, take the three-move path to even $\ell-1$ with $p'=0$, which is P by induction. This proves both assertions without ever needing a legal move out of column zero into column one.

## 6. The two replies to an opening

Let $c\geq5$ be odd. Test the opening $a$ to $(1,0)$. For the rest of this section call the first player X and the second Y. The only replies from $(1,0)$ are forward to $(2,0)$ and backward to $(0,1)$. Both are fresh.

**Y goes forward.** At $(2,0)$, X can continue forward to $(3,0)$. This produces a front with $\ell=c-4$ odd and $p=1$. Column one has one unused vertex, but Lemma 3 applies. The front is N for Y, so this choice loses for X.

The other choice at $(2,0)$ begins the path

$$(2,0)\longrightarrow(1,1)\longrightarrow(2,1)\longrightarrow(3,1).$$

Y is forced to move forward because $(0,0)$ is marked. X is then forced to move forward because $(1,0)$ is marked. Both vertices of column one have now been visited. At $(3,1)$ the front has $p=0$ because $(2,0)$ is marked, and $t=1\oplus w$. It is Y’s turn. By Lemma 2, this front is P exactly under the condition

$$(c\equiv1\pmod{4}\ \wedge\ w=1)\ \vee\ (c\equiv3\pmod{4}\ \wedge\ w=0).\qquad (3)$$

Thus X survives the forward reply exactly in (3). In particular, if (3) fails, Y already has a winning reply.

**Y goes backward.** Change coordinates to $G(i,d)=a+ib+dh$. Here the forward step is $b$ and the backward step is $a$. The same distinctness and edge formulas hold by interchanging $a$ and $b$. The three marked vertices in chronological order are

$$0=G(1,1),\qquad a=G(0,0),\qquad h=G(1,0).$$

X goes forward to $G(2,0)$ and Y must continue to $G(3,0)$ because $G(1,1)$ is used. The front has $p=1$ and odd $\ell=c-4$, hence is N for X by Lemma 3. This reply always fails for Y. Combining both replies proves the two odd rows of Theorem 1 for $c\geq5$.

## 7. Three columns and conclusion

It remains to check $c=3$. Retain the coordinates of Section 3 and test the opening $(1,0)$. Suppose first that $w=0$. Y has the same two options as above. The following lines give winning play for X starting with the destination of Y’s reply.

$$(2,0)\longrightarrow(1,1)\longrightarrow(2,1)\longrightarrow(0,1).$$

$$(0,1)\longrightarrow(2,0)\longrightarrow(1,1)\longrightarrow(2,1).$$

In the first line Y cannot move from $(1,1)$ to $(0,0)$. In the second line Y cannot wrap forward from $(2,0)$ to $(0,0)$. Thus Y’s intermediate moves are forced. At the end of each line both exits lead to visited vertices.

For $w=1$, Y replies to the opening by going forward to $(2,0)$. X must choose between $(0,1)$ and $(1,1)$. From either, Y can move to $(2,1)$, whose exits are $(0,0)$ and $(1,0)$, both already marked. This proves the necessity of $w=0$ for three columns and completes Theorem 1. Interchanging the step labels supplies the test for either opening.

## 8. Verification and scope

The Lean predicate `Gamma` expresses a P-position on the original cyclic group. `HalfTurn.conjecture411` proves its negation, and `HalfTurn.openings` proves the biconditional for a specified opening. The coordinate injection and both edge directions, the front recursions and all boundary cases are proved internally. Independently, direct search on marked vertices checked both choices for 190 ordered pairs with $a+b\leq20$, visiting 3,898,352 states in total. No finite computation enters the general proof.

The periodicity theorem for fixed step sets in [3] concerns varying board size. Here both steps can vary with the board.

For verification commands see the [study README](../README.md). The separate [`check.py`](../scripts/check.py) program uses the Python standard library.

### References

[1] X. L. Tan and M. D. Ward. [On Kotzig’s Nim](https://math.colgate.edu/~integers/og6/og6.pdf#page=25). INTEGERS 14 (2014), #G06, pp. 1–2 and 25, Conjecture 4.11.

[2] A. S. Fraenkel, A. Jaffray, A. Kotzig and G. Sabidussi. Modular nim. Theoretical Computer Science 143 (1995), 319–333.

[3] K. Liang. [A Finite Automaton Approach to Combinatorial Games](https://arxiv.org/abs/2608.13273). Preprint (2026), Section 4.
