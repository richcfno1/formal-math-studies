# Identifying patience and technology from proportional commons equilibria

**Resolved for the interior log-stock model.** Can a harvest table distinguish a productive ecosystem from patient users? In this discrete-time game, a table of exact stock shares determines **both the production matrix and the players' discount factors** precisely when two rank conditions and a count of calibrated types permit it. The [main result](lean/Main.lean) also gives a continuous family of observationally equivalent technologies whenever identification fails.

## What to check

There are $n\ge1$ interacting stocks and finitely many players. Everyone values all stocks with the same known positive log weights $c$. Players may have different discount factors. Elasticities are strictly positive and each row of the matrix $A$ sums to less than one. Let $X_i$ be the vector of player $i$'s extraction shares in a stationary proportional equilibrium. Write $r=1-\sum_i X_i$ for residual fractions and compute, coordinate by coordinate,

$$
q_i=c+c\,r/X_i,\qquad p_i=q_i-c.
$$

Count distinct rows of $X$ to get $m$. Count distinct rows among players whose discounts are known to get $k$. The [observable test](lean/Observable.lean) assumes the table already comes from the model.

| Observation | Identification |
| --- | --- |
| The $q_i$ fail to span $\mathbb R^n$ | Impossible even with all discounts known |
| The $q_i$ span and $m=n$ | Exactly when $k=n$ |
| The $q_i$ span, $m>n$ and the $p_i$ span | Exactly when $k\ge1$ |
| The $q_i$ span, $m>n$ and the $p_i$ fail to span | Exactly when $k\ge2$ |

In the last row technology is singular, the utility vector is cyclic and there are more distinct discounts than stocks. In this regime the [complete family of alternatives](lean/Families.lean) acts on reciprocal discounts by an affine transformation with positive slope, subject to admissibility and any known discounts. With a single calibrated player, every weighted growth response experiment works except for **one line of output weights**, the line through that player's $q_i$. Here a response experiment measures the weighted next log stock change for every input direction. A second game with a different, nonproportional vector of utility weights can also resolve that ambiguity.

The forward result proves unique equilibrium **among constant proportional profiles**. At this profile, from every initial log state, every different unilateral feasible path eventually loses by a positive margin in discounted prefix payoff. The proof permits arbitrarily small harvests and residuals. It imposes no convergence assumption on a deviator's payoff.

## Guide to the Lean proof

| Modules | Scope |
| --- | --- |
| [Technology](lean/Technology.lean), [Shadows](lean/Shadows.lean) | Positive technology, dual propagation, resolvent existence and sign |
| [Paths](lean/Paths.lean), [Terminal](lean/Terminal.lean), [Transversality](lean/Transversality.lean) | Actual log stocks, tangent comparison, uniform terminal bound, exact regret decomposition |
| [Optimal](lean/Optimal.lean), [Equilibrium](lean/Equilibrium.lean), [Policy](lean/Policy.lean) | Strict overtaking, first-order characterization and construction of Nash shares |
| [Probes](lean/Probes.lean), [Cyclicity](lean/Cyclicity.lean), [Rigidity](lean/Rigidity.lean) | When distinct shadow vectors span and how one extra discount restricts the matrix |
| [Ambiguity](lean/Ambiguity.lean), [Obstructions](lean/Obstructions.lean), [Threshold](lean/Threshold.lean) | One- and two-dimensional families, necessity of calibrations, sharp cutoffs |
| [Perturb](lean/Perturb.lean), [Market](lean/Market.lean), [Identification](lean/Identification.lean) | Realizability of every ambiguity direction and identification with repeated types |
| [Observable](lean/Observable.lean), [Families](lean/Families.lean), [Ordering](lean/Ordering.lean) | Data-only test, complete alternatives for a rich cyclic panel and reciprocal discount order |
| [Measurements](lean/Measurements.lean), [Shocks](lean/Shocks.lean), [Reweight](lean/Reweight.lean) | Linear side information, growth experiments, two preference regimes |
| [Interpolation](lean/Interpolation.lean), [ShortPanels](lean/ShortPanels.lean) | Independent local discount changes with at most $n$ distinct types in the cyclic case |
| [Examples](lean/Examples.lean), [Main](lean/Main.lean), [Audit](lean/Audit.lean) | Singular, invertible and noncyclic instances, combined diagnosis, all theorem checks |

[Technical notes](writeup/main.md) give the model, derivations, experimental checks and scope. This is an open-source study under Apache-2.0. ChatGPT developed the question, Lean proofs and experiments.

## Background and status

The [asymmetric Great Fish War](https://www.feem-web.it/ess/ess11/files/selected_papers/keoula.pdf#page=10) supplies the one-stock forward benchmark in Proposition 1 and Section 3.1, equation (3) of Breton and Keoula's GERAD note G–2010–73. [Two-species games](https://doi.org/10.1016/j.mbs.2019.01.004) and [blind gain calibration](https://arxiv.org/pdf/1501.06120#page=13) supply related models and linear identification ideas. The inverse question is posed and resolved here for the stated game. Literature review through 2026-12-27 found no identical classification. Priority remains unverified. This study has not undergone peer review. See [metadata](metadata.json) for search limits.

## Verification

From the repository root, with the pinned Lean and Mathlib versions,

```powershell
python -B studies/commons-discount-identification/scripts/check.py
python -B tools/verify_study.py studies/commons-discount-identification
python -B tools/validate_repo.py --strict-clean
```

[Audit output](verification/audit.txt) records definitions, statements and dependencies for all 152 named theorems. [Replay output](verification/verification.txt) records the Lean kernel check. [Nanoda](verification/nanoda.json) independently checks an export produced by [the optional script](scripts/nanoda.py). To repeat it, place `lean`, `leanexport` and `nanoda_bin` on `PATH`, set `LEAN_PATH` to the built Mathlib search path and run `python -B studies/commons-discount-identification/scripts/nanoda.py`. The exploration [script](scripts/check.py) supplies no proof premises.
