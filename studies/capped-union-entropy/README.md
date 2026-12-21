# Entropy of unions with a cap on every point frequency

**Verdict** — `disproved-with-nuance` for the [fixed-cap follow-up](https://mathoverflow.net/questions/437282/entropy-upper-bound-for-the-union-of-uniform-distributions-over-union-closed-fam/437287#comment1127192_437287) by Raffaele Scandone on MathOverflow, 27 December 2022. Frankl's conjecture remains open here.

Let $F$ be a finite union-closed family of $m>1$ sets. Draw $X,Y$ independently and uniformly from $F$. Write $p_i=\Pr(i\in X)$ and $R=H(X\cup Y)/\log m$.

**Can a fixed upper bound $u<1$ on every $p_i$ force a uniform bound $R\le v(u)<1$?** The answer is no for every $u>1/2$. In fact, one family has all $p_i<0.51$ and $R>0.99$. The margins can shrink independently, even on a **point-transitive, separating** family where every point occurs with the same probability strictly above one half.

**What happens at one half?** For each fixed $v<1$, Frankl's conjecture is equivalent to its restriction to families with $R>v$. Starting from any counterexample, the proof constructs another counterexample with $R>v$. A proportional loss at the cap $1/2$ would therefore imply Frankl. Whether such a loss holds at that cap is left open.

All statements use ordinary finite sets with binary union. The empty set is optional. The entropy is unconditional, in nats, with sampling **with replacement**. The bound controls the loss as a fraction of $\log m$. The point set may grow with the parameters.

## Reading the study

- [Technical notes and proof guide](writeup/main.md) give the two constructions, the counting argument, and prior work.
- [Metadata](metadata.json) records sources and the literature search. The original uncapped question already had [an answer by Anthony Quas](https://mathoverflow.net/a/437287).
- [Audit](lean/Audit.lean) prints all mathematical definitions, checks each theorem and its axioms, and includes small sanity checks.

All named results below are in namespace `Capped`.

| Module | What to inspect |
| --- | --- |
| [Above](lean/Above.lean) | `finite_example`, `capped_counterexample`, `UniformLoss`, `no_uniform_loss` |
| [Symmetric](lean/Symmetric.lean) | `transitive_counterexample` and the finite estimates for the projected family |
| [Project](lean/Project.lean), [Projected](lean/Projected.lean), [Separate](lean/Separate.lean), [Action](lean/Action.lean), [Majority](lean/Majority.lean) | Removal of markers, preservation of the union counts on each rectangle, symmetry and strict majority |
| [Main](lean/Main.lean) | `Frankl`, `HighEntropyTest`, `amplify_counterexample`, `frankl_iff_high`, `UniformLoss.frankl`, `unionEntropy_le` |
| [Entropy](lean/Entropy.lean) | The union distribution and `entropy_lower` for disjoint input rectangles |
| [Masks](lean/Masks.lean), [Layers](lean/Layers.lean), [PairCount](lean/PairCount.lean), [Counting](lean/Counting.lean), [Rates](lean/Rates.lean) | Even number of positions, free bits, union fibers, degrees and finite bounds |
| [Systems](lean/Systems.lean), [OddMasks](lean/OddMasks.lean), [Payload](lean/Payload.lean), [Auxiliary](lean/Auxiliary.lean) | Two systems built from a hypothetical counterexample |
| [Tensor](lean/Tensor.lean), [Assembly](lean/Assembly.lean), [Limit](lean/Limit.lean), [Almost](lean/Almost.lean) | Tensor powers, selection of the two exponents, `produce` |

## Verification

Use Lean 4.37.1 and the Mathlib revision in [metadata](metadata.json). Set `MATHLIB_DIR` as in the [repository guide](../../AI-CONTRIBUTING.md). From the repository root run

```bash
python -B tools/verify_study.py studies/capped-union-entropy
python -B tools/validate_repo.py --strict-clean
```

The [compilation and replay log](verification/verification.txt), [axiom audit](verification/audit.txt), [independent Nanoda check](verification/nanoda.json), and [file digests](verification/SHA256SUMS.txt) record the local verification. The independent check covers the 150 named theorem targets and their dependencies. The axiom allowlist is `propext`, `Classical.choice`, and `Quot.sound`.

## Scope and provenance

ChatGPT developed the study and Lean formalization. Literature checked through 2026-12-20 included the repository, MathOverflow, arXiv and public research notes. We found related product techniques and additive bounds. We found no prior resolution of the fixed-cap question in the sources checked. Priority and the interpretation of the source require human review.

Released under Apache-2.0 as Lean code and informal technical notes. [Independent audits](../../AI-CONTRIBUTING.md) are welcome.
