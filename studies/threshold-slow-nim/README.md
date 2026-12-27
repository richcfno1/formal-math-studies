# Optimal play in Slow A-Nim with a minimum number of stacks

**The printed conjecture is false.** Its triangular pattern works after correcting the middle row. The proofs here give a complete outcome test on every board, the duration under optimal play, and every possible size of a winning move.

In [Dufour and Heubach, INTEGERS 26 (2026), G3, Conjecture 1, p. 23](https://math.colgate.edu/~integers/aag3/aag3.pdf#page=23), a move selects **at least** $k$ nonempty stacks and takes one token from each. The last player able to move wins. The number selected can change at each turn. The results below hold for $1\le k\le n$ on $n$ stacks, including zero heights.

[Shivam Patel's earlier MathDB answer](https://mathdb.com/p/y09e18b52fb5/the-conjecture-on-p-positions-for-slow-setnim-with-at-least) already disproved the literal formula for each $k\ge3$. The contribution here is the full correction, its exact range of disagreement with the printed statement, and the associated strategy and duration results. The metadata records the prior disproof.

## A test on the original heights

For a vector $v$ of nonnegative integers, put

$$
 T(v)=\max\{t\ge0:\ \sum_i\min(v_i,t)\ge kt\}.
$$

For a board $x$, let $u=\lfloor x/2\rfloor$ and $v=\lceil x/2\rceil$, rounded coordinate by coordinate. Compute $m=T(u)$ and $c=T(v)$.

* **Outcome.** The player to move loses exactly when $m=c$.
* **Duration.** With the winner minimizing and the loser maximizing the remaining number of moves, the duration is $2m$ on a losing board and $2m+1$ otherwise. Every winning move has this optimal speed.
* **Winning sizes.** Let $p$ count the positive stacks and $b=\sum_i\min(v_i,m+1)-km$. There exists a winning move on exactly $a$ stacks if and only if
  $$
    \max(k,b-k+1)\le a\le\min(p,b).
  $$
  This interval is empty on a losing board.

For instance, with $k=3$, the position $(1,1,2,2,2)$ has both ranks equal to one. It is losing in two moves. With seven stacks of height one at the same threshold, the only winning sizes are five, six and seven. The [technical note](writeup/main.md) gives a rule for selecting actual stacks and an analogous interval for delaying moves.

## What the corrected grid says

First cap every height at $T(x)$. On this reduced board let $s$ be the total modulo $2k$ and $o$ the number of odd heights. The losing region is

$$
 o\le s,\qquad s+o\le2(k-1).
$$

The original statement imposes extra conditions at $s=k-1$. They exclude genuine losses. The printed rule is correct on every reduced board of width $n$ **if and only if** the parameters meet

$$
 k>1\quad\text{and}\quad
 \bigl(n=k\ \text{or}\ (k\text{ even and }n\text{ odd})\bigr).
$$

This equivalence concerns correctness on the entire width, including boards with empty stacks. The development gives witnesses with all stacks positive whenever $n>k$ and the test fails.

The proofs also classify restrictions on the legal sizes. A position-dependent rule preserves the outcomes on an entire width precisely when it retains at least one size in the displayed winning interval at every winning position. For a single fixed menu of sizes this forces **every** size $k,\ldots,n$. Explicit boards make each size separately indispensable.

## Lean map

All results are under `Threshold`. Only Lean's `Init` is imported.

| Module | Key results |
| --- | --- |
| [Capacity](lean/Capacity.lean) | `rank_iff`, `path_iff` give the capacity test and feasible lengths of play |
| [Rules](lean/Rules.lean) | `Losing`, `Clock`, `prune_fixed`, `project_iff`, `losing_project` give the rules and quotient |
| [Halves](lean/Halves.lean) | `Move.interlace`, `Drop.account`, `select` account for three types of stack |
| [Solution](lean/Solution.lean) | `losing_iff`, `winning_sizes`, `winning_speed`, `clock_correct` solve the full game |
| [Playable](lean/Playable.lean) | `unplayable`, `prune_remote` verify the coordinatewise reduction and duration |
| [Triangle](lean/Triangle.lean) | `grid`, `grid_all`, `printed_iff`, `accurate_iff` give the corrected and printed tests |
| [Policies](lean/Policies.lean) | `delay_sizes`, `same_iff`, `indispensable`, `static_iff` classify moves and policies |
| [Main](lean/Main.lean) | `unique_clock`, `playable_clock`, `order_independent` and concrete witnesses |
| [Audit](lean/Audit.lean) | Definitions, main theorem types and axiom reports for all 114 proofs |

The threshold game differs from exact slow $k$-Nim, where every move selects exactly $k$ stacks. The [critical-weight](../exact-slow-nim-critical-equality/) and [four-pile-move](../four-move-slow-nim-remoteness/) studies treat that separate game. The present results do not classify arbitrary move sets, misère play or nonzero Sprague–Grundy values.

The search through 2026-12-27 found prior counterexamples and special cases. It did not locate a complete solution with the strategy and size characterizations here. This technical study makes no peer-review or priority claim. See the [search record](metadata.json) and [proof guide](writeup/main.md).

## Reproduction

Run from the repository root with Lean 4.37.1 and Python 3.10 or later.

```sh
python -B tools/verify_study.py studies/threshold-slow-nim
python -B tools/validate_repo.py --strict-clean
python -B studies/threshold-slow-nim/scripts/check.py
```

The optional [finite checks](scripts/check.py) use only Python's standard library and supply no proof data. See the [replay log](verification/verification.txt), [audit](verification/audit.txt) and [file digests](verification/SHA256SUMS.txt). The repository's [Apache-2.0 license](../../LICENSE) applies.
