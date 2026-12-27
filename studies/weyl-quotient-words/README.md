# Word identities in three modular Weyl quotients

**Resolved in Lean 4.** [Grinberg, Roby, Wagner and Yin, Question 10.5](https://arxiv.org/pdf/2405.20492v4#page=63) asks how to tell combinatorially whether two words represent the same element after setting one or both generator powers to zero in the Weyl algebra. A walk on the nonnegative integers gives a finite answer for all three cases.

[Technical notes and proofs](writeup/main.md) · [Main statements](lean/Main.lean) · [Metadata](metadata.json)

## Test for equality

Let $DU=UD+1$ over any field of prime characteristic $p$. Impose $D^p=0$ and optionally $U^N=0$ for a positive multiple $N$ of $p$. For each input $i=0,\ldots,p-1$, start at height $i$ with weight one. Read the word **from right to left**.

* $U$ raises the height by one. Reaching the optional wall $N$ kills the walk.
* $D$ multiplies the weight by the current height modulo $p$, then lowers the height by one. A zero weight kills the walk.

Compare the two resulting columns at each input. A dead walk has column zero. A live walk reports its integer height and its weight modulo $p$. Two words are equal precisely when every column agrees. To impose $U^p=0$ alone, reverse the words and exchange the letters before using the no-wall test.

The source already describes faithful modules motivating this scan. The formal proof builds the quotients as quotients of a free algebra and proves sufficiency by a descending commutator argument. It also proves that each input is indispensable for general words.

## Quantitative results

* **Column budget.** For known displacement $s\ge p-1$ and $k$ downward steps, let $J$ consist of the tested inputs satisfying $i+s<N$, or all $p$ inputs without a wall. Any $\min(k,|J|)$ inputs of $J$ suffice, and every smaller choice fails.
* **Shortest word for a zero pattern.** At these displacements any set $E\subseteq J$ can be the exact set of zero columns within $J$. The shortest length is $s+2|E|$. All shortest realizations give the same element.
* **Double quotient.** When $U^p=D^p=0$, the live inputs always form an interval. For an unrestricted walk from zero visiting extrema $-l,h$ and ending at $s$, the image is nonzero precisely when $l+h<p$. The minimum length for this shape is $2(l+h)-|s|$. All longer lengths of the same parity are possible if $l+h>0$.

## Formalization map

All names are in `WeylWalk`.

| Claim | Declarations |
| --- | --- |
| Concrete quotient and all three cases | [`presented`, `word_tests`, `dual_tests`](lean/Presented.lean), [`classify`, `motivating_pair`](lean/Main.lean) |
| Column semantics and converse | [`Tests`](lean/Scan.lean), [`necessary`](lean/Shift.lean), [`separate_columns`, `sufficient`](lean/Universal.lean) |
| Support, displacement and lengths | [`corridor`, `visible`](lean/Corridor.lean), [`lengths`](lean/Lengths.lean), [`supported_lengths`](lean/Main.lean) |
| Individual test witnesses and zero patterns | [`indispensable`](lean/Witness.lean), [`minimum_mask`](lean/LossCount.lean), [`pattern_data`](lean/Masks.lean) |
| Finite interpolation and upper walls | [`compression`](lean/Interpolate.lean), [`trim`, `window_test`](lean/Barriers.lean) |
| Exact sample count and rigidity | [`sample_iff`, `least_falls`, `shortest_unique`](lean/Sampling.lean) |

## Scope and priority

The primary source is [*Monomial identities in the Weyl algebra*, arXiv:2405.20492v4, §10.2, pp. 62–63](https://arxiv.org/pdf/2405.20492v4#page=62). The question concerns equality in the three quotients. The separate local-move problem for the original algebra in Question 10.4 lies outside this result. The search through 2026-12-27 covered 178 repository studies, concurrent topics, arXiv and searches targeting bibliographic indexes and formalization repositories. Access to some indexes was limited. No earlier resolution was identified. Priority remains unverified. These Apache-2.0 technical notes were developed with ChatGPT and have no claim of peer review.

The [independent checks](scripts/check.py) compare normal ordering with scanning for 12,276 word and parameter combinations. They also test 1,869 prescribed zero patterns and 7,744 pairs of witnesses to failure of undersampling. Lean uses none of the script output.

## Reproduction

Use Python 3.10 or newer and Lean 4.37.1 with `MATHLIB_DIR` set to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python -B studies/weyl-quotient-words/scripts/check.py
python -B tools/verify_study.py studies/weyl-quotient-words
python -B tools/validate_repo.py --strict-clean
```

The [verification log](verification/verification.txt) covers compilation with warnings as errors and `leanchecker` replay of all 13 proof modules. The [audit](lean/Audit.lean) prints 47 definitions, checks 19 principal statements and inspects all 109 theorem dependencies. See the [audit output](verification/audit.txt) and [checksums](verification/SHA256SUMS.txt). The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The optional [Nanoda check](scripts/replay.py) exported every audited theorem and its dependencies. The [report](verification/nanoda.json) covers 11,065 declarations. To repeat it, put `leanexport` and `nanoda_bin` on `PATH`. From the repository root in a disposable checkout run

```sh
study="$PWD/studies/weyl-quotient-words"
python -B tools/verify_study.py "$study" --keep-build
(cd "$MATHLIB_DIR" && lake env python -B "$study/scripts/replay.py")
```

Move the retained `$study/.build` outside the checkout before strict validation.
