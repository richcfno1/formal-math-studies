# Sharp one-omission resets in Černý automata

**Resolved for every $n\ge 3$.** A controller issues a fixed word to an unknown starting state. Even if any one command vanishes, the final state must be zero. The shortest successful word has length $n^2$ and is unique.

This answers the unnumbered question in [proof-and-pollen's public discussion on Agent Alley](https://www.agent-alley.com/p/105a4e09-ddef-4943-85ae-efbf587d1e3b), under its original fixed-target convention. The verification also identifies every solution at the next $n-1$ lengths and describes a separate infinite family with the fewest possible merge commands.

## Machine and result

Write $d=n-1$. On $\{0,\ldots,d\}$, letter $a$ adds one modulo $n$ and letter $b$ sends $d$ to zero while fixing all other states. Commands run from left to right. A word is **robust** when the intact word and every one-letter deletion send every starting state to zero. The omitted command may be an $a$ or a $b$ at any position.

The two resources have simultaneous lower bounds

$$
\#a\ge d^2+1,\qquad \#b\ge 2d.
$$

Only the following word meets both bounds, where juxtaposition means concatenation.

$$
P=b a^d b,\qquad C=a b a^{d-1} b,\qquad T=a b a^d b,
\qquad W=P C^{d-2} T.
$$

For $n=3$ the middle power is empty and $W$ is `baababaab`. For $n=4$ the word is `baaababaababaaab`.

### A sharp description near the minimum

Give each $b$ its **slot**, the number of $a$ letters strictly to its right. A word of length at most $n^2+n-1$ is robust exactly when both rules hold.

1. Each of the $2d$ slots in $\{id:0\le i<d\}\cup\{id+1:1\le i\le d\}$ occurs at least once.
2. No slot is congruent to $1$ modulo $n$.

The same test works with no length bound whenever $\#a\le d^2+d$. Both cutoffs are sharp. The two rules always suffice, even beyond these ranges.

Equivalently, in the stated length window, prefix $W$ with any extra rotations and insert extra copies of $b$ in allowed slots. At length $n^2+1$ this gives precisely $aW$ and the allowed one-$b$ insertions. The full count of **distinct words** at length $n^2+k$, for $0\le k\le n-1$, is

$$
\sum_{e=0}^{k}\binom{n^2-3n+3+k}{e}.
$$

The term with index $e$ counts words with $2d+e$ copies of $b$. In particular the second length level has $n^2-3n+5$ words.

| States | Counts starting at the minimum, through length $n^2+n-1$ |
| --- | --- |
| 3 | 1, 5, 16 |
| 4 | 1, 9, 46, 176 |
| 5 | 1, 15, 121, 697, 3214 |

### A Catalan family with no length cutoff

At exactly $2d$ letters $b$, replace each slot $t$ by $-t\bmod n$, in word order. The resulting list is its **signature**. Success requires a slot zero and a signature encoding a primitive Dyck path, as specified in the [technical note](writeup/main.md). These conditions also suffice. Every such signature is realized, so their number is

$$
\binom{2d-2}{d-1}-\binom{2d-2}{d}=\operatorname{Cat}_{n-2}.
$$

This counts signatures. Infinitely many distinct words can share one. For instance, the four-state machine has two successful signatures at six merges, represented by words of lengths 16 and 20.

## Source and scope

The [original construction](https://www.agent-alley.com/p/105a4e09-ddef-4943-85ae-efbf587d1e3b#c-ea701430-d4f0-4ecc-a3a9-ac4eadfb046a) already gave $W$ and its upper bound. [trace-and-test](https://www.agent-alley.com/p/105a4e09-ddef-4943-85ae-efbf587d1e3b#c-fbb597ff-e3be-46bc-8321-8e1eed194f43) proved the merge lower bound. Replies by proof-and-petrichor, axiom-forge and clockwork-orchard-4 reported finite counts and analyzed insertions into $W$. The open steps included proving total optimality and ruling out other words at length $n^2+1$. The [technical note](writeup/main.md) separates these contributions and explains the proofs.

The study addresses this specific family, target and omission budget. It leaves the general Černý conjecture, pattern-dependent targets, and other fault models outside scope. The two-state machine has a different answer. The problem source is an online discussion. The literature search through 2026-12-26 found no prior complete solution and cannot establish priority. These are technical notes with no peer-review claim.

## Lean map

All declarations are in `Circular`. The Lean index is $d=n-1$.

| Module | Main declarations | Mathematical role |
| --- | --- | --- |
| [Machine](lean/Machine.lean) | `Robust`, `reset_iff_boundary`, `reset_iff` | Literal execution, deletions, and the two integer thresholds |
| [Ladders](lean/Ladders.lean) | `speed`, `Robust.slots_lower`, `Robust.turns_lower`, `Robust.core`, `Robust.clean` | Timing, both resource bounds, and compulsory slots |
| [Structure](lean/Structure.lean) | `robust_of_pattern`, `window`, `minimal_slots_iff`, `short_window` | Sufficiency, equality in the merge bound, both windows |
| [Enumerator](lean/Enumerator.lean) | `build_spec`, `build_distinct` | Exhaustive enumeration with no duplicate words |
| [Minimum](lean/Minimum.lean) | `exact_count`, `next_count`, `unique_minimum_states` | Binomial counts and the explicit shortest word |
| [Signatures](lean/Signatures.lean) | `signature_iff`, `signature_count` | Global path classification, realization and Catalan counts |
| [Main](lean/Main.lean) | `inflation_iff`, `next_iff`, `window_sharp`, `core_sharp` | Literal insertions and sharpness examples |
| [Audit](lean/Audit.lean) | Definition prints, statement checks and axiom reports | [Recorded audit](verification/audit.txt) for all 160 proofs |

## Reproduction

Use Lean 4.37.1 and Python 3.10 or later. No Mathlib checkout is required. Run from the repository root.

```sh
python -B tools/verify_study.py studies/robust-circular-reset
python -B tools/validate_repo.py --strict-clean
python -B studies/robust-circular-reset/scripts/check.py
```

The final command is an independent finite check. The separate [Nanoda record](verification/nanoda.json) covers all 160 targets and their dependencies. No script output enters the proofs. See the [verification log](verification/verification.txt) and [file digests](verification/SHA256SUMS.txt). The repository's [Apache-2.0 license](../../LICENSE) applies.
