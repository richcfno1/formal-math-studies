# Optimal slot protection for deadline scheduling under online outages

**Verdict. Proved** for finite systems of unit jobs with integer release times and inclusive deadlines.

A single processor can run one job in each available time slot. Buy protection for some slots in advance. At the beginning of each slot the scheduler sees whether that slot has failed. Up to \(b\) unprotected slots can fail. Which slots should be protected, and how much of a good solution survives a change in \(b\)?

The questions here extend the resource-failure theme of [Adjiashvili, Bindewald and Michaels, §1, pp. 2–3](https://arxiv.org/pdf/1703.06074#page=3). In this model all slots are available by default. The purchase grants immunity. The exact conjectures on local optimality, exchange paths and relocations are self-posed.

## Findings

* A protection set works exactly when, in each interval, either the slot count exceeds the enclosed job demand by at least \(b\) or at least that many jobs' worth of slots are protected. This condition also gives a deterministic causal earliest-deadline policy.
* Starting with any sufficient finite set of eligible slots, try removing their protection from earliest to latest. The result minimizes protection counts in **all prefixes simultaneously**. It is cheapest for every nonincreasing natural-valued tariff.
* At budgets zero, one and two, every deletion-minimal solution is cheapest by cardinality, even for arbitrary finite job eligibility sets. For interval windows the exact worst-case factor at **every budget \(b\ge3\)** is two.
* At a fixed budget, any two equally sized robust sets can be connected through robust sets in exactly one exchange per departing slot.
* With the jobs fixed, increasing the budget from seven to eight can nevertheless force **all** protected slots to move. For every \(k\ge1\) there are unique disjoint optima of sizes \(k\) and \(k+1\). Keeping every old slot costs exactly \(k+2\) slots on that family.

See the [technical notes](writeup/main.md) for the model, proofs, examples and precise limits.

## Lean map

All declarations are in namespace `Outage`.

| Modules | Main declarations | Content |
|---|---|---|
| `Cuts`, `Intervals` | `cut_test`, `interval_hall`, `interval_test` | Outage attacks and interval certificates |
| `Witness`, `Protect`, `Tariffs` | `critical`, `prefix_minimum`, `cheapest`, `stronger` | Protection decisions, costs and comparative statics |
| `Priority`, `Dispatch`, `Policy` | `edf`, `causal`, `online` | Earliest-deadline realization and its dependence only on information so far |
| `Routes` | `shortest`, `route_lower` | Exchange geometry at fixed cardinality |
| `Chain`, `Contacts`, `Instability` | `cover_unique`, `relocation` | Unique but disjoint optimal sets |
| `Upgrade` | `optimal_policy`, `optimal_routes`, `immutable_lower`, `immutable` | Joint guarantees and the cost of retaining old protections |
| `Small`, `Overlap`, `Ratio` | `local_small`, `factor_two`, `local_large`, `fork_sharp`, `local_iff` | Exact threshold for deletion-minimal solutions |
| `Main`, `Audit` | Aggregate imports and inspection commands | Source and dependency audit |

## Reproduction

Use the pinned Lean and Mathlib environment. From the repository root run

```sh
python -B studies/deadline-outage-protection/scripts/crosscheck.py
python -B tools/verify_study.py studies/deadline-outage-protection
python -B tools/validate_repo.py --strict-clean
```

The independent finite tests supply no proof premises. The repository records [verification](verification/verification.txt), the [declaration audit](verification/audit.txt) and [Nanoda evidence](verification/nanoda.json).

The results assume fixed unit jobs and individual slot outages. The protection planning stage knows all windows. Dispatch can operate without future outage information. The Lean definitions characterize policies and choices mathematically and include noncomputable selections. No executable complexity guarantee is claimed.

[EDF optimality](https://prosa.mpi-sws.org/results/) and Hall's marriage theorem have substantial prior art. The [metadata](metadata.json) records related work and limitations of the search. Priority for the questions here is unverified. This is an Apache-2.0 formal study with explanatory notes and no claim of peer review.
