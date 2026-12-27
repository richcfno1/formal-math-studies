# Exact two-hop restoration for multipartite link failures

**Proved.** Suppose a network is divided into groups. Inside each group, failed links separate its ports into shores. The traffic to repair goes between different shores of the same group. Can routes with many intermediate ports exploit spare capacity better than going out to a single relay and back?

For the weighted capacities and saturated endpoint demands below, **one two-hop plan is as powerful as unrestricted fractional routing**. The plan serves every traffic matrix with the same support restrictions and upper bounds, even when the original matrix changes. A cut test finds exactly when such a plan exists. For a uniform capacity multiplier it reduces to checking the groups in descending order of rate.

This is a self-posed network problem inspired by [Rui Zhang-Shen, Chapter 2, equation (2.2)](https://doi.org/10.1007/978-1-84882-765-3_2). The [mathematical notes](writeup/main.md) give the full conjecture, proofs, algorithms and prior work.

## Exact test

Port $u$ has positive weight $w_u$. In group $i$ its total incoming plus outgoing traffic is bounded by $r_iw_u$. Write $m_i$ for the sum of the port weights in that group. Between groups $i,j$ link $uv$ has shared bidirectional capacity $q_{ij}w_uw_v$ with symmetric $q_{ij}\ge0$.

Fix any traffic matrix attaining all endpoint bounds. It is routable if and only if, for every set $S$ of groups,
$$
\sum_{i\in S}m_i r_i\ \le\
\sum_{\{i,j\}:\ i\ne j,\ \{i,j\}\cap S\ne\varnothing}
q_{ij}m_i m_j .
$$
Each pair contributes once. Equality forces saturation of every individual intergroup link incident to $S$ in every feasible routing, and excludes unrelated transit traffic there.

When every $q_{ij}=h$ for $i\ne j$, only sets $S=\{i:r_i\ge r_k\}$ need checking. With at least two groups, the optimal $h$ is the largest quotient of required traffic by available capacity at $h=1$ on those prefixes. Any prescribed nonempty set leaving at least two other groups can be the only violating cut. Thus checking just the total and the largest single demand can fail.

The converse uses a saturated traffic matrix. Some support restrictions preclude such a matrix. Sufficiency of the cut inequalities for all bounded matrices holds without that assumption. Demands are splittable, failed links carry no traffic, and links within each shore may carry arbitrary traffic. The design is for a given failure pattern.

## Lean map

Namespace `Relay` is common to all proof modules.

| Modules | Results |
|---|---|
| [Credits](lean/Credits.lean), [Resource](lean/Resource.lean), [Shares](lean/Shares.lean) | `distribution` and `share_test` allocate common capacity |
| [Fabric](lean/Fabric.lean), [Escape](lean/Escape.lean), [Charges](lean/Charges.lean) | `Routes`, `escape`, `charge_shares` give the lower bound for unrestricted flows |
| [Plan](lean/Plan.lean), [RelayFlow](lean/RelayFlow.lean) | `safe_plan`, `utilization` and `route` construct and verify the common split |
| [Prefix](lean/Prefix.lean) | `ordering` and `prefix_test` reduce uniform cuts to rate prefixes |
| [Rigidity](lean/Rigidity.lean), [Traffic](lean/Traffic.lean) | `tight_links`, `no_transit`, `no_outsider` constrain every feasible flow |
| [Optimum](lean/Optimum.lean) | `exact_cuts`, `universality`, `optimum_iff`, `peak_plan` |
| [Family](lean/Family.lean), [Main](lean/Main.lean) | `unique_tight`, `binding` and `indispensable` prove sharpness |

## Reproduction

From the repository root, use the pinned Lean and Mathlib versions in [metadata.json](metadata.json).

```sh
python -B studies/multipartite-relay-cuts/scripts/checks.py
python -B tools/verify_study.py studies/multipartite-relay-cuts
python -B tools/validate_repo.py --strict-clean
```

The first command is an independent finite stress test using Python's standard library. The proof does not use its output. [Audit.lean](lean/Audit.lean) prints definitions, checks statements and lists dependencies. The repository verifier performs strict compilation and Lean kernel replay. The separate [Nanoda record](verification/nanoda.json) gives the 137 export targets, tool and source hashes, allowed dependencies and export checksum. Nanoda checked 10,785 declarations in that export.

This is a technical study under Apache-2.0. The literature search recorded in the metadata is incomplete. No priority or peer-review claim is made.
