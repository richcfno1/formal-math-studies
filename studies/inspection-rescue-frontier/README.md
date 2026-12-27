# Optimal randomized inspections against dependent hazards

A searcher privately randomizes the inspection order of $n$ sites. A hider chooses a safe target and a joint distribution of hazards at the other sites. Each other site must be hazardous with probability $p$ conditional on the target. The search succeeds if it reaches the target before any hazard.

Write $m=n-1$ and $u=mp-1$. Assume $n\ge4$ and $0<u<1$.

**The value is $1/2-u/6$.** The full solution in [Lean](lean/Main.lean) describes both optimal faces.

- A search law is optimal exactly when every site has expected rank $m/2$ counting from zero and every site comes last in each triple containing it with probability $1/3$.
- Pairwise precedence probabilities can differ from $1/2$. Their bias matrix must be skew with zero row sums. Every such direction occurs at a sufficiently small scale. A directed triangle gives a concrete example.
- For an admissible joint hiding law, optimality is equivalent to having one or two hazards almost surely and a conditionally uniform target given the union of hazards and target. The unconditional target is then uniform too.

The [technical notes](writeup/main.md) give quantitative bounds in both directions for nearly optimal searchers. A hider whose worst loss is within $\varepsilon$ of optimal places at most $12\varepsilon$ probability on other hazard counts. This last estimate holds even if only the overall mean number of hazards is fixed.

| Part | Proof files |
| --- | --- |
| Model, permutation totals, rescue probability | [Base](lean/Base.lean), [Identities](lean/Identities.lean), [Moments](lean/Moments.lean) |
| Strategy bounds and local exchanges | [Floor](lean/Floor.lean), [Baseline](lean/Baseline.lean), [Exchange](lean/Exchange.lean), [Stability](lean/Stability.lean) |
| Uniform law and realizable biases | [Uniform](lean/Uniform.lean), [Front](lean/Front.lean), [Transport](lean/Transport.lean) |
| Hiding laws and inversion | [Race](lean/Race.lean), [Blocks](lean/Blocks.lean), [Flat](lean/Flat.lean), [Dual](lean/Dual.lean), [Support](lean/Support.lean) |

The [independent calculation](scripts/check.py) enumerates the vertices of the hazard polytopes for four and five sites at $mp=3/2$ and evaluates a biased strategy directly on 674 target and vertex pairs. It also computes the equalizer codimensions $1,5,17,49,129$ for two through six sites. The proofs use none of these experiments.

## Reproduction

Use Lean 4.37.1 with the Mathlib revision in [metadata](metadata.json). From the repository root run

```sh
python -B tools/verify_study.py studies/inspection-rescue-frontier
python -B tools/validate_repo.py --strict-clean
python -B studies/inspection-rescue-frontier/scripts/check.py
```

The [verification log](verification/verification.txt) covers compilation and leanchecker replay of 16 modules. The [audit report](verification/audit.txt) includes the core definitions, principal statements and axiom dependencies of all 109 results. See also the [checksums](verification/SHA256SUMS.txt).

The optional [Nanoda replay](verification/nanoda.json) covered 109 theorem targets with 11,886 declarations including dependencies. Put `leanexport` and `nanoda_bin` on PATH. In a disposable checkout retain the verifier build with `--keep-build`, then from the pinned Mathlib checkout run `lake env python -B /absolute/path/to/studies/inspection-rescue-frontier/scripts/replay.py`. The build directory must be outside the study for strict validation.

## Scope

[Thomas Lidbetter's search game](https://arxiv.org/pdf/1902.05432#page=4) motivates the model. The conditional ambiguity set and inverse questions are posed here. The [search record](metadata.json) has limitations and priority is unverified. These are Apache-2.0 technical notes and code developed with ChatGPT without peer review.
