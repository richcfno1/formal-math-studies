# A frequency bound for separating union-closed families

**Verdict.** Lean proves a finite implication about the maximum column degree and a construction in the other direction. Frankl's conjecture remains open.

Let $c\le1$ be any universal lower bound for the maximum point frequency of a finite union-closed family with at least two distinct rows. Suppose a union-closed family on its nonempty union has $M$ rows and $n$ points with distinct incidence columns. Write $D$ for its largest column degree. If each point is absent at least $h\ge2$ times, then

$$
n+h\le M,\qquad
(h-1)^2\log h\le(1-c)h(M-n-1)\log M.
$$

Taking $h=M-D$ gives $D\ge cM+(1-c)(n+1)-2-M/\log M$ in this range. [The proof guide](writeup/main.md) derives the corresponding asymptotic optimum when $n/M$ tends to a fixed number strictly between zero and one. The finite inequalities and the construction are formalized. The limiting discussion and example substitutions of external constants are mathematical commentary.

## What Lean checks

All names use the `Slope` namespace. [Audit.lean](lean/Audit.lean) prints definitions, checks statements and reports the dependencies of every theorem.

| Modules | Selected declarations | Content |
| --- | --- | --- |
| SlopeDefs, Complement | `Universal`, `Cap`, `cap_of_universal`, `complement_data` | Complementation converts abundance into a bound on the rarest point. |
| Slices | `slices` | Remove the empty row and one distinguished row per point in the dual family. |
| Gram | `gram` | A list of slices simultaneously gives lower bounds on all column sums. |
| Products, Collect, PowerPool | `box_freq`, `pool` | Count disjoint-coordinate products and bound repeated rows by the smaller absorbing families. |
| Balance, Permuted | `pair_lt`, `permuted` | Permuting factors gives equal sizes and controls every distinct pair. |
| Padding, Mixture | `mixture` | Apply the universal bound to the chosen slices with extra singleton factors. |
| Estimates, Main | `frequency_transfer`, `frequency_linear`, `half_test` | Remove rounding errors and derive a sufficient condition for a half-frequency point. |
| Crown | `crown_data`, `crown_bound` | Replicate columns and add all co-singletons, with exact counts. |

## Scope and provenance

The parent question is the **Union-closed sets conjecture** in [Bruhn and Schaudt, Section 1, page 1](https://arxiv.org/pdf/1309.3297#page=1). This study asks the displayed finite transfer question. The universal premise ranges over all finite nonempty point types. The target family includes its whole ground set, as it does on its own union. Families are sets of distinct rows and may contain the empty row. The two-point power set satisfies the hypotheses at $h=2$ (`complement_sanity`), and `universal_zero` proves a universal premise without any outside input.

The [literature discussion](writeup/main.md#related-work) describes earlier row deletions, the mixture comparison and Hu's replication construction. The search through 20 December 2026 had indexing and access limits. Priority of the combined finite inequality is unverified. ChatGPT carried out the investigation and formalization. These technical notes have not been peer reviewed.

## Reproduction

Use Lean 4.37.1 and the pinned Mathlib revision in [metadata.json](metadata.json). Set `MATHLIB_DIR` to a built checkout and, if needed, `LEAN_BIN_DIR` to the Lean binary directory. From the repository root run

```sh
python -B tools/verify_study.py studies/separating-frequency-transfer
python -B tools/validate_repo.py --strict-clean
```

[Verification log](verification/verification.txt) · [Audit output](verification/audit.txt) · [Checksums](verification/SHA256SUMS.txt)

The independent Nanoda check covered 65 theorem targets and 18,825 declarations. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
