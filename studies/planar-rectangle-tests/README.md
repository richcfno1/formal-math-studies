# A sharp edge threshold for collinear tests of dyadic rectangle tensors

**Verdict.** Collinear evaluations do not determine triangle evaluations, even for disjoint unions of complete bipartite graphs with side sizes that are powers of two. The minimum edge count for ambiguity is **40 per layout**. It becomes **41** if both layouts must contain a designated singleton block.

## Question and answer

A layout is a finite list of pairs $(i,j)$ of nonnegative integers. Each pair denotes a separate $2^i$ by $2^j$ rectangle. Order is immaterial and repetitions are allowed. For distances $a=AC$, $b=BC$, $c=AB$ and $d=(a+b+c)/2>0$, put

$$
P_L(a,b,c)=\sum_{(i,j)\in L} 2^{ia/d+jb/d}.
$$

If two lists agree for every collinear placement of three distinct points in every order, must they agree on every triangle? This study asks the question independently. The evaluation comes from [OpenAI, *Arithmetic tensor geometry*, December 11, 2026 edition, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L255). For these direct sums of wire products, $P_L=2^{H/d}$ for every compatible planar functional $H$.

* Below 40 edges on each side, agreement on lines forces equality of the two lists up to permutation.
* With 40 edges each, one list gives a strictly larger value on **every** nondegenerate triangle. Adding a singleton to each preserves the separation and agreement on lines. At 41 edges the examples are induced subgraphs of the fifth power of the seven-edge graph in the [writeup](writeup/main.md).
* The formal model covers the explicit evaluation, the graph certificates and the edge threshold. The interpretation using the ATG spectral theorem and the change of basis from intersection tables are explained separately. The threshold concerns this class of rectangle layouts.

## Formal map

All declarations are in the namespace `RectTest`.

| Module | Main declarations | Result |
| --- | --- | --- |
| [Layouts](lean/Layouts.lean) | `X`, `Y`, `value`, `sizes` | Lists, generating function and edge counts |
| [Embedding](lean/Embedding.lean) | `fifthEdge_iff`, `induced_X`, `induced_Y` | Five-letter words, multiplicities and exact adjacency |
| [Price](lean/Price.lean) | `difference`, `line`, `interior`, `powers` | Factorization, agreement on lines, separation on triangles and under positive powers |
| [Sections](lean/Sections.lean) | `lines_of_prices` | Three sets of coefficient identities from collinear evaluations |
| [Margins](lean/Margins.lean) | `high` | Cancellation of every cell with $i+j\ge5$ below 64 edges |
| [Low](lean/Low.lean), [Minimum](lean/Minimum.lean) | `expand`, `recover` | Remaining integer constraints force identical counts below 40 edges |
| [Main](lean/Main.lean) | `sharp_lower`, `sharp_example`, `bottom_lower`, `fifth_power_separation` | Sharp thresholds and combined statement |

## Reproduction

From the repository root, with the pinned Lean and Mathlib environment described in [VERIFICATION.md](../../VERIFICATION.md), run

```sh
python -B tools/verify_study.py studies/planar-rectangle-tests
python -B tools/validate_repo.py --strict-clean
```

[Audit.lean](lean/Audit.lean) prints 23 definitions and checks the dependencies of all 35 theorems. A separate local Lean export and Nanoda replay checked 20,149 declarations including dependencies. The repository verifier runs the required Lean kernel replay.

## Prior work and limits

Hajdu and Tijdeman's [absorption tomography theorem](https://math.unideb.hu/sites/default/files/inline-files/emtom.pdf#page=5) gives the underlying polynomial construction. The question studied here concerns its geometric evaluation, edge threshold and realization. The literature check on 2026-12-20 was incomplete, as detailed in [metadata.json](metadata.json). No claim of priority or peer review is made. The study does not settle Frankl's conjecture.
