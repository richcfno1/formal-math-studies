# A block size bound with two sampling laws

**Proved for finite families.** The conditional size estimate below concerns a subproblem of [Frankl's union-closed sets conjecture](https://arxiv.org/pdf/1309.3297#page=1). The general conjecture remains open in this study.

Take $M>0$ distinct sets closed under union. Divide the ground set into $k$ blocks, each meeting at most half the rows. A row has a support $S$ recording which blocks it meets and a tag determining $S$. Choose active blocks $C(x)$ containing all blocks whose contents vary in the tag class of row $x$.

Pair uniform rows so that each side still sees the independent distribution of its whole row, the partner's active set, and the partner's hits on its own active set. The entropy $U$ of the union support may change. With $H$ the entropy of one tag and $L=\ln M$, Lean proves

$$
 L^2\le(k+1)\big[(L+2k\ln 2)H-L(U-\ln 2)\big].
$$

The [full statement and proof](writeup/main.md) allow an adjustable cutoff and a matrix correction. In particular one can subtract twice the sum of the normalized error parameters from $k+1$ at a cost controlled by the independent fourth moment. For any order, `predicted_transport` constructs the coefficients from conditional hit probabilities and proves the fourth moment bound $192k^2$.

**Asymptotic application (paper proof).** The [proof guide](writeup/proof-guide.md) derives $\limsup_{k\to\infty} (\log_2 M)/k^2\le0.04714999$ for such partitions. Lean checks the transport theorem and the final numerical comparison under explicit assumptions. The entropy estimates, sampling construction and limit argument in the guide remain outside Lean. The guide also gives a paper example with limiting coefficient $(1-h_2(1/4))/4$ when only the private projection weights are retained. This explains why the proof needs actual block contents.

## Sources and scope

The question here extends [Long's block rank estimate, equations (1)–(3)](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/research/full-conjecture/union-products/support-rank.md) and [the independent support bound in PR #149](https://github.com/richcfno1/formal-math-studies/blob/2c6ba06d1c693109cb4fe53fd5050c2dab614824/studies/block-support-entropy/writeup/main.md). The initial counting and projector modules reuse and trim the latter Lean development. Companion project notes *StrictRank* and *RankGapBound* by the Frankl-Bridge group motivated changing partners after identifying the exceptional positions. The guide also uses their local stability argument. The finite transfer via two nonnegative terms allows the matrix correction to be retained.

The empty row and empty blocks are allowed. The row family and joint sample space must be nonempty. The block threshold includes equality. A common finite uniform space models rational pair probabilities. The factor two example concerns general additive transfers only. This study makes no claim of an optimal coefficient or a uniform subquadratic bound.

## Lean map

| Modules | Declarations | Content |
|---|---|---|
| BlockDefs, Means, Prices, Info, Charges | `charges` | Probability on finite sets and entropy weights |
| Cells, Weights, FamilyBlocks, Tagged | `window_size`, `tagged_reveals` | Recovering both private projections in the same support class |
| Views, Transfer | `split_visible`, `cap_transfer`, `cap_sum` | Moving the truncated estimate between laws |
| AdaptivePrice, Transport | `capped_info`, `transported_square` | Smoothed output probabilities and the independent second moment |
| SupportRank, TestKernel, PairTest | `projector`, `tested_rank`, `transport_test` | Projection and test under the independent law |
| FamilyTest, Main | `family_bound`, `family_test`, `entropy_transport` | Inequalities (1), (2) and the one-bit specialization |
| Fourth, Innovation, Main | `residual_le`, `innov_dim`, `paired_innovation` | Inequality (3) with moment hypotheses |
| Prediction, Normalize, MomentStep, Moment, Main | `noise_zero`, `innovation_fourth`, `predicted_transport` | Concrete normalized predictor and moment estimate |
| Window, RateCertificate | `deficit_ceiling`, `gap_certificate`, `aggregate_rate` | Numerical comparison given local bounds and two entropy inequalities |
| Examples | `permute_right`, `diagonal_free`, `bit_counts`, `cap_two_sharp` | Admissible permutations and binary boundary tests |

## Reproduction

ChatGPT developed and formalized the estimates. Searches through 20 December 2026 had access and indexing limits. Priority remains unverified. These notes have not been peer reviewed.

Use Lean 4.37.1 and the Mathlib revision in [metadata.json](metadata.json). Set `MATHLIB_DIR` to its built checkout and, if needed, `LEAN_BIN_DIR` to the Lean binary directory. Run from the repository root

```sh
python -B studies/recoupled-block-bound/scripts/rate.py
python -B studies/recoupled-block-bound/scripts/check_pair.py
python -B studies/recoupled-block-bound/scripts/check_relaxation.py
python -B tools/verify_study.py studies/recoupled-block-bound
python -B tools/validate_repo.py --strict-clean
```

The first three commands use Python 3.10 or later with assertions enabled. The first two verify the scalar margins by rational arithmetic and test 245 cuts, respectively. In the latter test the views are checked exactly and the entropy comparison uses a tolerance of $10^{-10}$. The third tests the auxiliary construction on eight primes.

[Verification log](verification/verification.txt) · [Audit output](verification/audit.txt) · [Checksums](verification/SHA256SUMS.txt)

Independent Nanoda replay checked 30,066 declarations for 107 targets with only `propext`, `Classical.choice` and `Quot.sound` permitted.
