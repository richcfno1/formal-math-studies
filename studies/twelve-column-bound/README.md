# Column distances and a twelve-column test for small union-closed families

**Verdict: partial.** Lean proves a correction to the second moment of distances between random columns of a binary table and three estimates used in a twelve-column entropy comparison. No size threshold for Frankl's conjecture is asserted as a Lean theorem.

For columns $i,j$ let $d_{ij}$ be half the probability that a random row disagrees on them. Draw $i,j$ independently from a common law and set $T=d_{ij}$, $\mu=\mathbb E T$. For an upper bound $D$ on the distances the formal result gives

$$
 \mathbb E T^2\le D\mu-(D-1/3)_+(\mu-D/2)_+ .
$$

The correction is $1/300$ on an explicit five-row example. Both probability laws may have zero weights. Rows or columns can repeat in this theorem.

**Supplementary calculation.** The [mathematical argument](writeup/main.md) with its [local counting guide](writeup/proof-guide.md) applies these estimates to a union-closed family of **distinct** finite sets with nonempty union. The empty set counts if present. Subject to the stated upstream results and numerical checks, a family with every degree strictly below half has at least **577** members. This calculation uses Python and external results outside kernel replay. It neither resolves the general conjecture nor establishes a sharp minimum.

## Formal scope

Names are in the namespace `TwelveColumnBound`. The [audit](verification/audit.txt) includes definitions, main statements and dependencies for all 23 theorems.

| Module | Theorem | What is checked |
|---|---|---|
| [Moment](lean/Moment.lean) | `pair_far`, `moment_bound` | Weighted triangle-free edge bound and corrected second moment for symmetric distances satisfying the triangle-sum condition |
| [Moment](lean/Moment.lean) | `dist_tri`, `mean_dist` | Triangle-sum condition from bits and identification of the mean with the difference of the first two score moments |
| [Main](lean/Main.lean) | `column_bound`, `box_bound`, `sample_values` | Binary-table inequality, uniform improvement near a distance node and a strict example |
| [Tail](lean/Tail.lean) | `light_subset` | Three score bounds when two heavier columns are in reserve |
| [Tail](lean/Tail.lean) | `five_charge` | Ordinary-edge cost estimate assuming the stated containment relations and separate cost bounds |
| [Tail](lean/Tail.lean) | `triples_needed` | At least 44 triples from link counts on nine points, conditional on the incidence hypotheses and triangle caps |

The link caps themselves, existence of an independent six, entropy reductions, comparison tables, coverage and 577-member deduction are outside the Lean proof. No script or numerical certificate is imported by the Lean modules.

## Sources and search

Christopher D. Long's [Hexagon preprint 2612.01184v8](https://hexagonmath.org/pdf/2612.01184v8), dated 16 December 2026, gives the formulation on page 1, Section 1, and Theorem 1 states “Every counterexample to Frankl’s conjecture has at least 521 members.” Its Corollary 2 gives a larger bound **under a third-degree restriction**. Section 3 uses $\mathbb E T^2\le D\mu$. The comparison here also uses Sections 2–7 of that work and the fourteen-point theorem it cites. The graph argument behind the correction is a case of [Motzkin and Straus (1965)](https://doi.org/10.4153/CJM-1965-053-6).

Searches on 21 December 2026 covered study metadata, arXiv, Hexagon, GitHub including Long's repository and formal-conjectures, title and citation searches, OEIS and Erdős Problems. Public indexing of Google Scholar, zbMATH and MathSciNet was limited. No priority or peer-review claim is made.

## Replaying Lean

From the repository root use the pinned Lean 4.37.1 binaries and an already built Mathlib checkout. In Bash run

~~~bash
export MATHLIB_DIR=/absolute/path/to/mathlib4
test "$(git -C "$MATHLIB_DIR" rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
python3 -B tools/verify_study.py studies/twelve-column-bound
python3 -B tools/validate_repo.py --strict-clean
~~~

The standard verifier compiles with warnings as errors, checks the axiom allowlist, replays the proof modules via `leanchecker` and regenerates [verification artifacts](verification/verification.txt). An additional independent Nanoda run checked all 23 targets with their dependencies. The standard commands above do not run Nanoda.

## Separate numerical replay

Use Python 3.10 or newer with assertions enabled. The local enumeration needs only the standard library. For the size calculation inspect and obtain [Long's package](https://github.com/long-mathematics/frankl-union-closed-sets/tree/18258f3fbf294ec1a6cb84071dc7559620c16998/research/finite521) separately. Preserve LF line endings including on Windows, since CRLF conversion changes the hashes. No upstream source file or numerical table is distributed here. The hash check identifies the expected version. These commands execute its Python code, including during the extension calculation.

~~~bash
set -eo pipefail
study="$PWD/studies/twelve-column-bound"
python3 -IB "$study/scripts/independent.py"
checkout="$(mktemp -d)/long"
git -c core.autocrlf=false clone --filter=blob:none --no-checkout \
  https://github.com/long-mathematics/frankl-union-closed-sets.git "$checkout"
git -C "$checkout" -c core.autocrlf=false checkout \
  18258f3fbf294ec1a6cb84071dc7559620c16998 -- research/finite521
pkg="$checkout/research/finite521"
(
  cd "$pkg"
  echo '7060e88f4064f4fa0033e96c9c4ef239abdea4e2411cf06d1cb33881ebe5204f  SHA256SUMS' | sha256sum -c -
  sha256sum -c SHA256SUMS
  python3 -IB tables.py 4 | diff -u tables.txt -
  python3 -IB replay.py 4 | diff -u replay.txt -
  python3 -IB audit.py | diff -u audit.txt -
)
python3 -IB "$study/scripts/extend.py" "$pkg"
~~~

The local run ends with `PASS independent sets`. The pinned package has 21 manifest entries and 86 comparison rows in use. The table, replay and diagnostic audit outputs matched the supplied records in a local rerun, comparing by line. The diagnostic audit includes random samples, which play no role in the proof. The separate fourteen-point package was not rerun. Expected extension output follows.

~~~text
Scalar intervals [4299, 40887, 3489]
Sizes 521 553 cells 1095 [(0, 253), (1, 275), (4, 4), (30, 563)]
Sizes 555 575 cells 1104 [(0, 261), (1, 259), (4, 3), (30, 461), (105, 3), (110, 117)]
PASS extension
~~~
