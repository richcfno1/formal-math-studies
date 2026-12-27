# Where common stable matchings admit simultaneous rounding

**Verdict. Proved** for the precise questions below. The problem statements are self-posed extensions of [Gangam, Mai, Raju and Vazirani, §4.4, LP (2), Lemma 35 and Theorems 24–26](https://arxiv.org/pdf/2601.07959#page=36). Their thresholds count participants who change preferences. Here the location of changed comparisons matters, even if everyone changes a list.

Each profile gives complete strict preferences in a balanced one-to-one market. On passing between two profiles, mark a worker–firm edge if **both endpoints** change some comparison involving this edge. A *mask* is any bipartite graph allowed to contain all marked edges.

* **Common quantiles.** For every pair of reports fitting a mask and every common fractional stable assignment, the row orders on positive support coincide exactly when the mask is acyclic. The equivalence concerns a universal guarantee over reports and assignments. It is also an exact test for universally identical interval rounding.
* **Common mixtures.** If two worker rows of the mask are empty, acyclicity is necessary and sufficient for every such fractional assignment to split into common stable marriages. Every cyclic mask with these spare rows permits a failed decomposition already at denominator two.
* **Many reports.** If the reports can be connected by acyclic comparisons, every feasible point has a simultaneous ordered decomposition. Integer assignments of mass \(d\ge0\) split into exactly \(d\) common matchings counted with multiplicity.
* **A different obstruction.** Cyclic rank lists have an exact intersection formula in terms of periods. For every \(n\ge3\) two such profiles have just one common fractional point, the matrix with all entries \(1/n\). An integer point of mass \(d\ge0\) exists precisely when \(n\mid d\).

The proof works over linearly ordered commutative rings. Use mass one over the reals for fractional assignments. For the denominator-two test use mass \(2w\) with \(w>0\), for instance \(w=1/2\) over the reals or \(w=1\) over the integers. The results do not extend by assertion to ties, incomplete lists, unequal market sizes or separate side constraints.

## Proof map

Every declaration below belongs to `Marriage`. [Technical notes](writeup/main.md) give the exact conventions, proofs, examples and boundaries of the claims.

| Modules | Main declarations | Content |
|---|---|---|
| `Mass`, `Quantile` | `tight`, `rounding`, `slice_stable` | Tightness on positive cells and the reversed column intervals |
| `Changes`, `Orders` | `change_at`, `simultaneous`, `exact_alignment` | Identifying changes, synchronizing across reports and recovering support order |
| `Samples`, `Decompose` | `decompose`, `integer_decompose` | Finite integration and integer decomposition |
| `Atoms`, `Bridge`, `Mask`, `Obstruction` | `mixture`, `mask_bound`, `obstruction` | Two opposing choices tied to a common auxiliary pair |
| `Frontier`, `Synchrony` | `sharp`, `mask_iff`, `synchrony_iff` | Universal converses with and without spare rows |
| `Circular`, `Band`, `Simplex` | `all_bands`, `simplex`, `common_simplex` | Period equations for two cyclic profiles |
| `Denominator` | `common_atom`, `force_uniform`, `adjacent_step`, `denominator` | Existence of a stable marriage and exact integral scales |
| `Main`, `Audit` | Aggregate imports and inspection commands | Declaration and dependency audit |

## Reproduction

From the repository root, with its pinned Lean and Mathlib environment, run

```sh
python -B studies/stable-matching-change-masks/scripts/crosscheck.py
python -B tools/verify_study.py studies/stable-matching-change-masks
python -B tools/validate_repo.py --strict-clean
```

The diagnostic search is independent of the proofs. See [verification](verification/verification.txt), [audit](verification/audit.txt) and the [independent Nanoda record](verification/nanoda.json). All proofs are local to this study apart from the pinned library.

## Research status

The stable matching constraints and [single-profile rounding](https://doi.org/10.1287/moor.23.4.874) are classical. The mask tests and period questions here were motivated by the known four-by-four example in [Figure 11 of the source preprint](https://arxiv.org/pdf/2601.07959#page=38). The literature search recorded in [metadata](metadata.json) is incomplete. Priority remains unverified. This is an Apache-2.0 formal study with explanatory notes, without a claim of peer review.
