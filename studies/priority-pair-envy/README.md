# Exact envy tests for biased insertion lotteries in serial dictatorship

Two people join a fixed queue. Their positions, their relative order and the gap between them may all be correlated. What can the lottery guarantee about how much one person values the other's allocation?

Write $A$ for the observer, $B$ for the other person and $N-1$ for the number of outsiders. Each takes at most one item. With values in $[0,1]$, consider the guarantee

$$
\mathbb E[u_A(B)] \le C\,\mathbb E[u_A(A)]+z.
$$

For $C,z\ge0$ and any law on the two insertion positions and order, **the guarantee holds if and only if a family of $(N+1)(N+2)/2$ binary tests passes**. Each test has an explicit preference profile realizing its value simultaneously at every position. Some tests coincide, so the count refers to the indexed family and can include redundant inequalities. No enumeration of profiles is needed.

Three consequences give the tests practical meaning.

- Requiring zero additive envy in both directions at $C=1$ forces consecutive positions and an even split of the two orders at each position. With additive allowance $z$, the expected number of outsiders between the pair is at most $2(N-1)z$. The coefficient is sharp.
- For uniform positions and orientations and $C\ge1$, the least allowance is the maximum of zero and a single quadratic evaluated at its best integer point, divided by $N(N+1)$. At $C=1$ this is $\lfloor N^2/4\rfloor/[N(N+1)]$.
- Fix $C\ge1$. Among all report-independent distributions on priority orders, the uniform distribution minimizes the allowance $z$ needed to guarantee the inequality for every ordered pair. A lower certificate for any competing law needs only identical outsiders. The proof reindexes full permutations by moving the pair to the front and preserving the order of everyone else. See the [technical notes](writeup/main.md).

The question is formulated here using [Connor et al., Section 3](https://arxiv.org/pdf/2607.03463#page=8) as the starting point. Their uniform $\sqrt{2}$ guarantee and the [earlier RSD lower bound](https://arxiv.org/pdf/2304.03706) are prior work. The result here concerns the two-position law itself, including biased weights, affine offsets and rigidity. Novelty is unverified.

| Lean file | Results in namespace `Priority` |
| --- | --- |
| [Priority](lean/Priority.lean) | Ranked choice, deletion coupling, stock cutoffs |
| [Lottery](lean/Lottery.lean) | `entry_bound`, `envelope`, `sufficient` |
| [Witness](lean/Witness.lean) | `scripted_entry`, `fair_iff` |
| [Stability](lean/Stability.lean) | `block_rigidity`, `symmetric_iff`, `apart_bound`, `apart_sharp` |
| [Uniform](lean/Uniform.lean) | `uniform_iff`, `additive_iff`, `peak_iff`, `peak_test` |
| [Main](lean/Main.lean) | `equalizers`, `orders_balanced`, `marginal_size`, `bad_ordered_pair`, `full_minimax` and `full_iff` |

## Reproduction

The [metadata](metadata.json) pins Lean and Mathlib. From the repository root run

```bash
python -B studies/priority-pair-envy/scripts/check.py
python -B tools/verify_study.py studies/priority-pair-envy
python -B tools/validate_repo.py --strict-clean
```

The [independent checks](scripts/check.py) use exact integers. The [audit](lean/Audit.lean) covers 105 theorems. See [audit output](verification/audit.txt), [replay log](verification/verification.txt) and [checksums](verification/SHA256SUMS.txt).
