# A block count bound using the entropy of union supports

**Verdict.** Lean proves a stronger size restriction for a partition problem associated with Frankl's conjecture. The conjecture remains open.

Take a finite nonempty union-closed family of $M$ distinct rows. Assign each point to one of $k$ blocks. Suppose each block meets at most half of the rows. Put $L=\log_2 M$ and $\delta=1-h_2(1/4)=\tfrac34\log_2 3-1$, where $h_2$ denotes binary entropy in bits. Then

$$
  L^2\le (k+1)\big[k^2+(1+\delta k)L\big].
$$

A simpler bound with rational coefficients is

$$
  L\le \frac{77}{408}k(k+1)+\frac{63}{10}k+1.
$$

If every point occurs in at most half of the rows, $k$ can be taken to be the number of inclusion-maximal incidence columns. On a separating family the columns are distinct. If a family with this many maximal columns exceeds the rational bound, some point occurs in **strictly more than half** the rows.

## Why this question

[Long's rank estimate, equations (1)–(3)](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/research/full-conjecture/union-products/support-rank.md) gives $L\le k(k+1)$ and a refinement in terms of affine dimension and entropy. This study asks how much of the counting estimate can be recovered from the blocks met by the **output union**. The main result improves the leading coefficient of the bound depending only on $k$ from 1 to $\delta\approx0.188722$. For instance, with ten blocks the quadratic bound gives $L<53$ in place of $L\le110$. The [writeup](writeup/main.md) gives the calculation and discusses the scope of the comparison.

The parent problem appears in [Bruhn and Schaudt, Union-closed sets conjecture, Section 1, page 1](https://arxiv.org/pdf/1309.3297#page=1). Block frequencies can exceed individual frequencies, so the theorem applies only to partitions satisfying the stated hypothesis. A singleton partition may have far too many blocks to give a contradiction.

## Proof map

Declarations are in namespace `BlockBound`. Lean uses natural logarithms. Dividing the quadratic inequality by $(\ln 2)^2$ gives the display above.

| Modules | Selected declarations | Mathematical role |
| --- | --- | --- |
| BlockDefs, Means, Info, Charges | `Sparse`, `info_cross`, `charges` | Uniform observations, cross entropy and chain-rule weights |
| Prices, Cells, Weights | `price`, `window_size`, `reveals` | Two private projections fit inside one output fiber |
| SupportRank, SecondMoment | `support_rank`, `square_upper`, `weight_bound` | Projector trace lower bound and an entropy correction to the second moment |
| BitDefs, ConvexBit, ScalarBit | `convex_gap`, `scalar_bit` | Sharp additive loss for a product of independent conditional probabilities |
| BitRate, Histories, ReadBits | `rate_entropy`, `refine_bit`, `union_loss` | Sum the scalar estimate over the block indicators |
| LabelEntropy, Consequences | `label_lower`, `quadratic_param` | Alternative bounds for a specified ratio of output to input entropy |
| Numerical, SharpBits | `beta_upper_exact`, `add_loss_numeric` | Integer certificate and rational bound |
| FamilyBlocks, Main | `block_entropy`, `block_quadratic`, `block_size`, `maximal_size`, `strict_majority` | Apply the inequalities to union-closed families |

Blocks may be empty. The empty row is allowed. The two-point power set realizes equality in the block-frequency hypothesis (`block_sanity`). `maximal` counts maximal points, including tied copies. The writeup explains how to remove duplicate columns or use the block theorem with one representative per distinct maximal column.

## Review and reproduction

ChatGPT carried out the research and formalization. Searches through 20 December 2026 identified the prior rank method. Some searches had access and indexing limitations. Priority of the quantitative refinement is unverified. These technical notes have not been peer reviewed.

Use Lean 4.37.1 and the pinned Mathlib revision in [metadata.json](metadata.json). Set `MATHLIB_DIR` to the built checkout and, if needed, `LEAN_BIN_DIR` to the Lean binary directory. From the repository root run

```sh
python -B tools/verify_study.py studies/block-support-entropy
python -B tools/validate_repo.py --strict-clean
```

[Verification log](verification/verification.txt) · [Audit output](verification/audit.txt) · [Checksums](verification/SHA256SUMS.txt)

The independent Nanoda replay checked 36,773 declarations for 107 targets. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
