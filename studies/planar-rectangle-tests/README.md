# A sharp edge threshold for collinear tests of dyadic rectangle tensors

**Verdict.** Two layouts can agree at every placement of three distinct points on a line and differ at **every nondegenerate triangle**. The smallest examples have 40 edges per layout. If both layouts must include a designated singleton block, the threshold is 41. The 41-edge examples also come from intersection-closed families of 21 rows on each side.

## What the tests measure

A layout is a finite list of pairs $(i,j)$ of nonnegative integers. Each entry means a fresh complete bipartite graph on $2^i$ left and $2^j$ right vertices. Repetition is allowed. Put $a=AC$, $b=BC$, $c=AB$ and $d=(a+b+c)/2>0$. The test is

$$
P_L(a,b,c)=\sum_{(i,j)\in L} 2^{(ia+jb)/d}.
$$

For an edge tensor, the third party labels every edge separately. The wire and direct sum rules of [OpenAI, *Arithmetic tensor geometry*, December 11, 2026 edition, Theorem 1.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L255) give $P_L=2^{H/d}$ on nonempty layouts for every compatible planar spectral functional $H$. The reconstruction question here was formulated for this study.

The [writeup](writeup/main.md) derives the strict separation and explains two realizations inside powers of a small intersection table. The fifth power uses a change of basis **before** selecting rows. The 27th power allows selection of actual rows from the two product families. In the latter example each table has 401 empty entries and 40 distinct nonempty entries. The two tables also agree in all subset entropies under uniform independent inputs.

## What Lean checks

All declarations are in the namespace `RectTest`.

| Module | Main declarations | Result |
| --- | --- | --- |
| [Layouts](lean/Layouts.lean) | `X`, `Y`, `value`, `sizes` | The lists, polynomial and edge counts |
| [Price](lean/Price.lean) | `difference`, `line`, `interior`, `powers` | Factorization and strict comparison on every triangle and every positive power |
| [Spectral](lean/Spectral.lean) | `WireRules`, `rules_exist`, `evaluation`, `spectral_line`, `spectral_interior` | Consistency of two pricing rules on layouts and the comparison for any score satisfying them |
| [Sections](lean/Sections.lean) | `lines_of_prices` | Three coefficient profiles from collinear evaluations |
| [Margins](lean/Margins.lean) | `high` | Cancellation of all cells with $i+j\ge5$ below 64 edges |
| [Low](lean/Low.lean), [Minimum](lean/Minimum.lean) | `expand`, `recover` | Remaining integer constraints force equal multiplicities below 40 edges |
| [Embedding](lean/Embedding.lean) | `fifthEdge_iff`, `induced_X`, `induced_Y` | Induced graph copies in the fifth power |
| [Tables](lean/Tables.lean) | `meet_position`, `mask_ext`, `raw_X`, `raw_Y` | 27-bit row masks, closure, block sizes, output multiplicities and both row profiles |
| [Change](lean/Change.lean) | `raw_to_edge`, `edge_to_raw`, `realized_forms` | Invertible local changes on the trilinear forms over every commutative ring |
| [Main](lean/Main.lean) | `sharp_lower`, `sharp_example`, `bottom_lower`, `fifth_power_separation`, `closed_separation` | Thresholds and combined separation statements |

The ATG existence theorem on complex tensors is an external input. Lean derives the result on lists from its two pricing rules. The [technical note](writeup/main.md) supplies the interpretation of the formal trilinear identities as basis changes for ATG, the initial reduction of the small table to a seven-edge graph, and the entropy and wire comparisons. The edge thresholds apply only to the specified rectangle layouts. The construction gives no general frequency bound for intersection-closed families.

## Reproduction

From the repository root, with the pinned Lean and Mathlib environment described in [VERIFICATION.md](../../VERIFICATION.md), run

```sh
python -B tools/verify_study.py studies/planar-rectangle-tests
python -B tools/validate_repo.py --strict-clean
```

[Audit.lean](lean/Audit.lean) prints 41 definitions and checks the dependencies of all 55 theorems. The repository verifier runs Lean kernel replay. A separate local Lean export and Nanoda run checked 20,292 declarations including dependencies.

## Prior work and limits

Hajdu and Tijdeman's [absorption tomography theorem](https://math.unideb.hu/sites/default/files/inline-files/emtom.pdf#page=5) gives the underlying polynomial construction. This study considers its geometric evaluation, sharp edge count and realizations. The literature search through 2026-12-21 had access limits, detailed in [metadata.json](metadata.json). No priority or peer review is claimed.
