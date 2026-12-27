# Which semigroups maximize bounded-chain families of normalized ideals?

[Question 6.3 of Casabella, D'Anna and García-Sánchez](https://arxiv.org/pdf/2302.09647#page=19) asks for bounds on the inclusion width of normalized ideals. [The Omega Institute's trureturing note](https://the-omega-institute.github.io/trureturing-mdbook/Problems/casabella-danna-garcia-sanchez-ideal-width.html) gives the sharp ordinary width bound and a maximizer. Here we classify **all** maximizing semigroups, extend the problem to families with up to $h+1$ members in any chain and refine the lower bound using rank capacities.

## Answer

Let $m=d+1>1$ be the multiplicity and $g=dq+r$ the genus, with $0\le r<d$. Write $P_j(z)=1+z+\cdots+z^j$. The **largest possible width** among all such semigroups is

$$
[z^{\lfloor g/2\rfloor}]\,P_{q+1}(z)^r P_q(z)^{d-r}.
$$

The semigroup of multiples of $m$ together with all integers strictly above $mq+r$ attains it. This is the unique maximizer except that for $m=3$ a semigroup attains equality precisely when its Kunz coordinates differ by at most one.

For general $h\ge0$, multiply the product by $P_h$ and take the coefficient of degree $\lfloor(g+h)/2\rfloor$. The same semigroup attains the maximum. If $h>0$ the exception disappears. For $m=1$ the answer is always one.

The proof uses a strict loss of width for an inverted residue pair. Missing even a large subset of a box need not reduce its width, so the equality classification requires more than the count of all ideals.

## Example and scope

For $\langle5,11,17,18\rangle$ a kernel-checked certificate covers all 167 normalized ideals by 25 chains and exhibits 25 incomparable ideals. The example's width was already given in the source. The [notes](writeup/main.md) explain an arithmetic discrepancy in the preprint and the sharper lower bound from rank capacities.

We treat inclusion only. The extremal formula does not compute the width of every individual semigroup. Priority is unverified.

## Lean entry points

All results are in `IdealWidth`.

| Result | File |
| --- | --- |
| `width_envelope`, `width_bounds`, `multiplicity_one` | [Main](lean/Main.lean) |
| `envelope`, `full_extremal` | [Extremizers](lean/Extremizers.lean) |
| `profile_bound`, `ordinary_attains` | [Families](lean/Families.lean), [Realization](lean/Realization.lean) |
| `inversion_strict`, `inner_stair`, `multiplicity_three` | [Inversions](lean/Inversions.lean), [Lower](lean/Lower.lean) |
| `sperner`, `omit_edge`, `equality_flat` | [Sperner](lean/Sperner.lean), [Omission](lean/Omission.lean), [Balance](lean/Balance.lean) |
| `capacity_bound`, `sample_exact` | [RankBudget](lean/RankBudget.lean), [ExampleWidth](lean/ExampleWidth.lean) |

## Reproduction

Run these commands from the repository root with Lean 4.37.1 and the Mathlib revision in [metadata.json](metadata.json).

```sh
python -B studies/semigroup-ideal-profiles/scripts/check.py
python -B tools/verify_study.py studies/semigroup-ideal-profiles
python -B tools/validate_repo.py --strict-clean
```

The Python test needs only the standard library. No result of that test is assumed by Lean. The verifier compiles with warnings as errors, checks the [audit](verification/audit.txt) and performs [kernel replay](verification/verification.txt).

The additional [Nanoda record](verification/nanoda.json) lists 183 targets, source and tool hashes, configuration and results. To repeat this separate check, compile all modules in dependency order, prepend the isolated build directory to `LEAN_PATH` with the same dependencies, and run `leanexport Main --` followed by the target names in order. Pipe the unmodified output to `nanoda_bin config.json` with the recorded `config` object as that file.
