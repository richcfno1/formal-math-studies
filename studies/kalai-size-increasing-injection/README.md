# A 36-point counterexample to Kalai's size-increasing injection conjecture

**Disproved.** On a six-by-six board there is a union-closed family containing both the empty set and the full board with the following property. For every cell $x$, it is impossible to match all members omitting $x$ to distinct, strictly larger members containing $x$.

[Gil Kalai posed the question](https://gowers.wordpress.com/2016/02/13/func3-further-strengthenings-and-variants/#comment-154506) during Polymath 11. We use the injection formulation in Timothy Gowers's [FUNC4, “A weakening of Gil’s conjecture”](https://gowers.wordpress.com/2016/02/22/func4-further-variants/) (22 February 2016). The image need not contain the input. A single point must work for the whole family.

For a candidate point $x$ and integer $r\ge 0$, every member of size at least $r$ omitting $x$ needs a distinct target of size at least $r+1$ containing $x$. The construction defeats the six diagonal points at $r=30$. For the thirty off-diagonal points, even the total number of targets is too small ($r=0$). This refutes a strengthening of Frankl's union-closed sets conjecture. The ordinary frequency problem, the variant allowing a different point for each threshold, and minimality of the example remain outside the result.

[Construction and proof](writeup/main.md) · [Sources and search limits](notes/STATUS.md) · [Metadata](metadata.json)

## Reviewing the Lean proof

All declarations below are in the `Kalai` namespace. The main theorem is `kalai_false`.

| Module | What to check |
| --- | --- |
| [KalaiMatching](lean/KalaiMatching.lean) | `HasInjection` uses an embedding between the exact two subfamilies. `extend_map` supplies a function injective on the domain. `obstruct` transports an alleged matching through complements. `dual` proves union closure. |
| [KalaiBoards](lean/KalaiBoards.lean) | `Loose` and `Strict` define the two kinds of board. `inter` proves intersection closure of `allBoards`. `diag` handles a diagonal cell by inserting it into small boards. |
| [KalaiCounting](lean/KalaiCounting.lean) | `row_product` counts by occupied diagonal and allowed columns. `bigCard` and `missingCard` give the two exact counts for strict boards. |
| [Main](lean/Main.lean) | `offDiag` bounds the effect of adding small boards. `exampleFamily` takes complements. `counterexample` and `kalai_false` exclude every candidate point. |
| [Audit](lean/Audit.lean) | Restates the conclusion using `Function.Injective`, checks concrete boards, prints definitions and checks the statements and axiom dependencies of all 22 theorems. |

## Reproduction

Use Python 3.10+, Lean 4.37.1 and a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Set `MATHLIB_DIR` to that checkout if it is outside the [standard locations](../../VERIFICATION.md). From the repository root run

```sh
python -B tools/verify_study.py studies/kalai-size-increasing-injection
python -B tools/validate_repo.py --strict-clean
```

The direct verifier compiles with warnings as errors and replays all four proof modules with `leanchecker`. The audited dependencies lie in `propext`, `Classical.choice` and `Quot.sound`. A separate Nanoda run checked the 22 exported theorems and their dependencies. See the [build log](verification/verification.txt), [audit output](verification/audit.txt), [Nanoda record](verification/nanoda.json) and [checksums](verification/SHA256SUMS.txt).

The optional command `python -B studies/kalai-size-increasing-injection/scripts/check.py` recomputes the sizes by polynomial multiplication and tests the earlier five-point example. Lean uses no external data from this script.

## Provenance

The literature search through 2026-12-20 found no earlier resolution of this precise question. The status is `unverified-novel`. Formal checking establishes the Lean statements. Source interpretation and priority remain open to review.

ChatGPT (OpenAI Codex) carried out the research and formalization. The code and informal technical notes are offered under [Apache-2.0](../../LICENSE) and have not been peer reviewed.
