# Eternal domination on trees and the order of play

> Technical notes for the [Lean formalization](../README.md). This informal exposition accompanies open-source code and has not been peer reviewed.

**Summary.** Clow and van Bommel asked whether equality of static and eternal distance-$k$ domination forces equality at half the radius. Under the usual online rule we characterize equality on all finite trees and prove their implication for every even $k$. Each odd $k$ admits a counterexample with a sharp factor of two. If responses may use the whole future attack list, the factor is unbounded for each $k\geq2$.

## 1   Two kinds of defense

A guard may move up to $k$ edges per turn. Every attack must be met by some guard. The distinction between planning the entire response and reacting one turn at a time already matters when $k=2$.

**Examples at radius two.** A tree with three arms of length three admits three guards when the list is known in advance and needs four online. A tree with two arms of length three can also accommodate any positive number of arms of length two with three guards under advance planning.

We use the online model of Cox, Meger and Messinger [2] and separately examine the quantifiers printed on p. 31 of [1]. Both readings of Conjecture 8.2 fail. The proofs explain why the even case depends on the interpretation.

## 2   Rules and statements

Let $T$ be a finite tree. Write $d$ for graph distance and $B_k(p)$ for the closed ball. The least number of such balls covering $T$ is $\gamma_k$. A configuration lists the positions of the guards, allowing repetitions. A move matches the old positions to the new ones with every displacement at most $k$.

**Online defense.** Write $E_k$ for the minimum number of guards admitting a nonempty family of configurations closed under defense. From each member and for each vertex $v$ there must be a move to another member, possibly the same one, occupying $v$. Every member covers the tree at radius $k$. This is the family formulation of [2].

**Scheduled defense.** Write $F_k$ for the minimum size of a fixed initial configuration from which each finite attack list admits a sequence of moves occupying each target in turn. This uses exactly the requirements in [1, p. 31]. No further condition is imposed on intermediate configurations. The initial one covers the tree because all one-term lists are possible.

Put $h=\lfloor k/2\rfloor$. The standard comparison is

$$\gamma_k\leq F_k\leq E_k\leq\gamma_h.\qquad (1)$$

For the last inequality, keep one guard in each radius-$h$ ball of a cover. Any two points in that ball are at distance at most $2h\leq k$.

**Conjecture 8.2 of [1].** For $k>2$, if the eternal number equals $\gamma_k$, it also equals $\gamma_h$. We first prove a criterion for $E_k=\gamma_k$ and then treat $F_k$ separately.

## 3   A packing with as many points as guards

A packing is a set of points at pairwise distance greater than $2k$. Their radius-$k$ balls are disjoint, so any radius-$k$ cover needs at least as many centers as there are packing points.

**Lemma 1.** Every finite tree has a packing of size $\gamma_k$.

We use the four-point inequality for the tree metric,

$$d(a,b)+d(c,d)\leq\max\{d(a,c)+d(b,d),d(a,d)+d(b,c)\}.\qquad (2)$$

For completeness, induct on $d(a,b)$. When $a=b$ use the triangle inequality. Otherwise let $v$ be the first step from $a$ to $b$. If both $c,d$ lie on the $v$ side of the edge $av$, apply induction with $v$ in place of $a$ and add one. If $c$ lies on the $a$ side, $d(b,c)=d(b,a)+d(a,c)$, which with the triangle inequality suffices. The case of $d$ is symmetric.

**Proof of Lemma 1.** Root the tree at $a$. Among the remaining vertices choose $b$ farthest from $a$. Place a guard at $z$, the point $k$ steps from $b$ towards $a$, stopping at $a$ if necessary. Delete from consideration every remaining vertex $y$ at distance at most $2k$ from $b$.

Every deleted vertex is within $k$ of $z$. If $z=a$ this follows from maximal depth. Otherwise apply (2) to $z,y,b,a$. We have $d(z,b)=k$, $d(z,a)=d(b,a)-k$ and $d(y,a)\leq d(b,a)$. Thus $d(z,y)+d(b,a)\leq k+d(b,a)$.

Continue until no vertex remains. The chosen points $b$ form a packing, and the guards at the corresponding points $z$ give a cover of the same size.

## 4   A constraint on guard transfers

Fix a packing $P$ of size $m=\gamma_k$. Every covering configuration with $m$ guards has exactly one guard in each $B_k(p)$ for $p\in P$. All guards are accounted for, even when repeated positions are allowed.

**Lemma 2.** Suppose two successive covering configurations of size $m$ occupy $x$ and $y$, respectively, in the same ball $B_k(a)$ with $a\in P$. Then $d(x,y)\leq k$.

**Proof.** Suppose $d(x,y)>k$. Define

$$U=\{u:d(a,u)>k,\ d(x,u)<d(a,u)\}.$$

If $u\in U$ and $d(u,v)\leq k$, (2) gives

$$d(x,v)+d(a,u)\leq\max\{d(x,a)+d(v,u),d(x,u)+d(v,a)\}.$$

Consequently either $d(x,v)\leq k$ or $v\in U$. When $v$ lies outside $B_k(a)$ the first alternative also implies $v\in U$.

Each other packing ball lies wholly in $U$ or misses it. Indeed if it meets $U$, apply the preceding observation first to its center and then to each point of the ball. Both steps stay outside $B_k(a)$.

Hence the number of guards in $U$ is the same before and after the move. No guard in $U$ can move to $y$, by the two alternatives and $d(x,y)>k$. Every such guard must therefore remain in $U$, since $y$ is the only new position in $B_k(a)$. The guard at $x$ must also go outside this ball and its destination is within $k$ of $x$, hence in $U$. This contradicts the count.

## 5   Equality and parity

**Theorem 3.** For any maximum packing $P$, equality $E_k=\gamma_k$ holds if and only if the balls $B_k(p)$ for $p\in P$ cover the tree and each has diameter at most $k$.

**Proof.** With $\gamma_k$ guards, every vertex must be occupiable, so the balls cover. Attack any two vertices of a ball consecutively. Both responses cover the tree. Lemma 2 bounds the distance between the targets. Conversely, station one guard in each ball and let it answer every attack in its ball. This is a defense that needs no advance information.

The same criterion applies if the attack list is known but every intermediate and final configuration must cover. The necessity argument uses only lists of length two with covering responses.

**Theorem 4.** Suppose $E_k=\gamma_k$ and $h=\lfloor k/2\rfloor$. Then $\gamma_h\leq 2\gamma_k$. For even $k$, $\gamma_h=\gamma_k$.

**Proof.** By Lemma 1 choose a packing $Q$ of size $\gamma_h$ for radius $h$. Two distinct points of $Q$ in the same ball of Theorem 3 have distance greater than $2h$ and at most $k$.

For even $k$ this is impossible. Thus each ball contains at most one point of $Q$, and (1) gives equality. For odd $k$ any such pair has distance exactly $k$. A tree is bipartite, so each ball contains at most one point of $Q$ in each part.

Combining (1) and Theorem 4, for even $k$ we have an equivalence on every tree,

$$E_k=\gamma_k\quad\Longleftrightarrow\quad\gamma_k=\gamma_h.$$

For every odd $k$ the path of length $k$ has $\gamma_k=E_k=1$. Its endpoints are more than $2h$ apart. Thus $\gamma_h=2$, proving sharpness and refuting the conjecture in the online model.

## 6   Three guards on a known schedule

**Lemma 5.** Suppose a connected graph of diameter at most $3k$ has three starting positions which cover at radius $k$, and each starting position is within $2k$ of every vertex. Then $F_k\leq3$.

**Proof.** Assign the first attack to a guard who can reach it in one move. Put this guard first and the other two in either order. Cycle through these three guards repeatedly, assigning one attack to each in turn.

The second guard has two moves to reach the second target. The third has three moves. From then on each guard has three moves between its assigned attacks, enough by the diameter bound. Walk along shortest paths and wait if needed. This constructs the schedule for any given finite list. It requires knowledge of future attacks.

**Theorem 6.** Fix $k\geq2$. For every positive integer $s$ there is a tree with

$$\gamma_k=F_k=3,\qquad \gamma_h\geq s+2.\qquad (3)$$

**Proof.** Join two arms of length $k+1$ and $s$ arms of length $k$ at a common hub, as in Section 1. The two long tips and one short tip are pairwise farther than $2k$, giving the lower bound three.

Place guards at the hub and one step along each long arm. They cover at radius $k$. Each is at distance at most $k+2\leq2k$ from every vertex, and the diameter is $2k+2\leq3k$. Apply Lemma 5.

Finally take the point at distance $k$ from the hub on every arm. Their pairwise distances are $2k>2h$, proving (3). The ratio $\gamma_h/F_k$ has no finite upper bound even at fixed $k$ under the premise of the conjecture.

## 7   A direct comparison

Consider a tree with three arms each of length $k+1$, for any $k\geq2$. Its values are

$$\gamma_k=F_k=3,\qquad E_k=\gamma_h=4.\qquad (4)$$

The three tips form a packing. Placing one guard a step along each arm gives a cover satisfying Lemma 5. This proves the first two values.

The radius-$k$ balls about the tips omit the hub, so Theorem 3 excludes three guards online. For a radius-$h$ cover, use the hub and one point on each arm at depth $k+1-h$. The hub covers depths through $h$. The three other balls cover depths from $k+1-2h\leq2$ through the tips. This proves (4) by (1).

**Independent checks.** The accompanying `scripts/example.py` generates all 48 unlabeled trees with one through eight vertices by successively adding a leaf and identifying duplicates by rooted tree encodings. To test equality with $\gamma_k$, it starts with all minimum covers. It repeatedly removes configurations unable to answer some attack within the remaining family. All 192 tests agree with Theorem 3.

| Radius | Trees tested | Equality online |
|---|---|---|
| $1$ | $48$ | $6$ |
| $2$ | $48$ | $12$ |
| $3$ | $48$ | $18$ |
| $4$ | $48$ | $33$ |

For (4) at $k=2,3$, a separate test tracks all possible configurations after each attack list. It verifies that the empty set of possibilities is unreachable, even though three guards cannot defend online.

## 8   Formalization and limits

The Lean development uses Mathlib’s `SimpleGraph.IsTree` and graph distance. `minimum_set` and `set_bound` identify the static number with minimum set cardinality, even though guard positions use tuples with repetitions. The theorems `source_iff` and `strategy_iff` explicitly allow a new matching of the positions at every move.

`FourPoint` derives (2) from unique paths. `maximum` proves the packing lemma. The proof of `short` in `Transfer` matches both configurations to the packing. A forbidden transfer would induce an injection of a finite set of ball indices into itself missing the index of the attacked ball.

`classification` gives Theorem 3. `guarded_iff` handles schedules with covering responses at the static minimum. `Guards.online_iff` proves that the implication holds for all trees exactly at even radii. `Uneven.unbounded` gives Theorem 6. `Guards.counterexample` addresses the quantifiers of [1], and `game_counterexample` addresses [2]’s family model.

In the scheduling argument, `rotation` inducts on the attack list, always keeping the next guard within one move of its target and the following guard within two moves. This accounts for short lists as well.

The finite experiments are auxiliary. A search through December 19, 2026 found no prior resolution of [1, Conjecture 8.2]. Priority is uncertain. We leave the complexity question in [1, Conjecture 8.1] open.

### References

[1] A. Clow and C. van Bommel. Eternal distance-2 domination in trees. Ars Combinatoria 163 (2025), 29–49. [DOI](https://doi.org/10.61091/ars163-03) · [Definition, p. 31](https://combinatorialpress.com/article/ars/Volume%20163/eternal-distance-2-domination-in-trees.pdf#page=3) · [Conjecture 8.2, p. 47](https://combinatorialpress.com/article/ars/Volume%20163/eternal-distance-2-domination-in-trees.pdf#page=19).

[2] D. Cox, E. Meger and M. E. Messinger. Eternal distance-k domination on graphs. La Matematica 2 (2023), 283–302. [Preprint, Definition 3](https://arxiv.org/pdf/2104.03835#page=4).

## Reproducing the finite checks

From the study directory run `python -B scripts/example.py`. The computation is separate from the [formal verification](../README.md).
