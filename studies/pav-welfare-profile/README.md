# Exact welfare guarantees and extremal electorates for Thiele approval rules

**Proved in Lean 4.** Suppose a committee has eight seats. Proportional Approval Voting (PAV) always retains at least half the total approvals of an optimal committee. If replacing two members suffices to reach an optimum, this rises to $17/23$. Both bounds are attained with nine voters. Every nine-voter election attaining either bound at the specified distance has a prescribed pattern of approvals on the two committees.

## Result

A voter approving $s$ elected candidates gives the committee score $\sum_{i=0}^{s-1}a_i$, with $1=a_0\ge a_1\ge\cdots\ge0$. PAV has $a_i=1/(i+1)$. Welfare counts approvals without discounting. Consider a score maximizer $W$ and a welfare maximizer $U$ with $k=d+r$ seats each, $r$ shared, and $d>0$. For each $0\le s\le k$ put $m_s=\min(r,s)$. The infimum of welfare ratios over finite unweighted elections is

$$
q_a(r,d)=\min_{0\le s\le k}
\frac{s+(k-s)a_s}{d+m_s+(r-m_s)a_s}.
$$

The same value applies with distance **at most** $d$. Every committee stable against single swaps satisfies the lower bound against every rival of the specified size and distance. An exact identity separates slack from the voters and the swaps. It also yields an equality test and a tolerance for approximate optimization.

For PAV the minimum is attained. With unrestricted distance its value is

$$
\frac{k+s^2}{k(s+1)}
\qquad\text{for any integer }s\ge0\text{ with }
s(s+1)\le k+1\le(s+1)(s+2).
$$

For $k\ge2$ and positive comparison welfare, tight PAV instances require at least $k+1$ voters. At that size the approval pattern consists of a bloc and private supporters. There is a sharp gap above this minimum in the number of represented voters. When $k\ge6$, local equality implies simultaneous global optimality of the two committees for their respective objectives on their union. A five-seat instance shows why the threshold matters. The [technical note](writeup/main.md) gives the precise hypotheses, constructions and proofs.

## Formalization map

Names below are in the `Approval` namespace. [Main](lean/Main.lean) imports the entire development. The [audit](lean/Audit.lean) prints the core definitions, checks every theorem statement and requests its axiom dependencies.

| Claim | Modules and declarations |
| --- | --- |
| Election semantics and the weighted sum of swaps | [Ballot](lean/Ballot.lean), [Exchanges](lean/Exchanges.lean) · `charge_balance` |
| Finite profile, three residuals and the universal lower bound | [Profile](lean/Profile.lean), [Certificate](lean/Certificate.lean) · `decompose`, [Accounting](lean/Accounting.lean) · `accounting`, `stable_bound` |
| Equality and approximate swaps | [Rigidity](lean/Rigidity.lean) · `equality_iff`, `approximate_bound`, [Rounding](lean/Rounding.lean) · `rounded_bound`, `pav_rounding` |
| Realization and arithmetic obstruction | [Bloc](lean/Bloc.lean), [Realization](lean/Realization.lean) · `realize`, [Approximation](lean/Approximation.lean) · `exact_profile`, [Attainment](lean/Attainment.lean) · `attainment_iff`, [Main](lean/Main.lean) · `thiele_profile` |
| All PAV minimizers, distance monotonicity and unrestricted value | [Harmonic](lean/Harmonic.lean), [Minimizers](lean/Minimizers.lean) · `minimizer_iff`, [Envelope](lean/Envelope.lean) · `pav_value`, [Main](lean/Main.lean) · `pav_profile`, `pav_remainder` |
| Smallest elections and their classification | [Electorate](lean/Electorate.lean) · `Extremal.equal_mass`, [Population](lean/Population.lean) · `Extremal.population`, [Columns](lean/Columns.lean), [Minimal](lean/Minimal.lean) · `minimal_iff`, [Size](lean/Size.lean) · `minimal_witness` |
| Gap in represented population and infinite sharpness family | [Gap](lean/Gap.lean) · `Extremal.gap`, [Partition](lean/Partition.lean) · `Partition.attained` |
| Local equality and global optimality | [Global](lean/Global.lean) · `Extremal.global`, [Five](lean/Five.lean) · `Five.counterexample` |

## Scope and sources

The source problem is the utilitarian guarantee of [Lackner and Skowron (2020), Definition 1 and Theorem 2](https://www.dbai.tuwien.ac.at/proj/sudema/papers/aij-guarantees.pdf#page=7). [Skowron, Theorem 4 and Proposition 4](https://comsoc-community.org/assets/proceedings/comsoc-2023/PiotrSkowron.pdf#page=28) give bounds for convex marginals. [Baychkov (2026), Corollary 22](https://arxiv.org/pdf/2611.33521#page=21) gives a sharper PAV lower bound for swap-stable committees. The exact refinement by overlap and the questions about equality are posed here. The search recorded in [metadata](metadata.json) found no equivalent full result as of 2026-12-26. Priority is unverified. This AI-assisted technical note has had no peer review.

Ballots may be empty. All tied winners are eligible. Ratios require positive welfare in the denominator. At distance zero the committees agree, and their ratio is one whenever defined. The rules maximize the entire committee score. Sequential rules and fixed tie-breaking procedures are outside the claim.

## Reproduction

Use Lean 4.37.1 and the Mathlib revision in [metadata](metadata.json). From the repository root run

```sh
python -B tools/verify_study.py studies/pav-welfare-profile
python -B tools/validate_repo.py --strict-clean
python -B studies/pav-welfare-profile/scripts/check_profiles.py
```

The [verification log](verification/verification.txt) records compilation with warnings as errors and kernel replay for 24 proof modules. The [audit output](verification/audit.txt) covers 129 theorem declarations. The [independent finite checks](scripts/check_profiles.py) test 100,380 ballot cases, 15,563 committee comparisons and 4,844 anonymous electorates with up to four voters. They supply no proof inputs. See also the [file hashes](verification/SHA256SUMS.txt).

The optional [Nanoda report](verification/nanoda.json) covers all 129 targets and their dependencies, 11,870 declarations in total. To reproduce it in a disposable checkout, put `leanexport` and `nanoda_bin` on the executable search path. Use absolute paths to the built Mathlib and this checkout below. Run strict validation before retaining a build directory.

```sh
python -B tools/verify_study.py studies/pav-welfare-profile --keep-build
cd /path/to/mathlib
lake env python -B /path/to/formal-math-studies/studies/pav-welfare-profile/scripts/replay.py
```
