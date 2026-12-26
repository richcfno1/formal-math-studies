# Which logistic redistributions are possible?

Fix local growth and a stationary reference profile. Vary the finite directed network, allowing reducibility and arbitrarily small or large rates. Which gains and losses can occur together at a positive equilibrium?

**The ratio has no gaps.** Use reference units, with growth $a_i x_i(K_i-x_i)$ and $a_i,K_i>0$. Give each unit gained above capacity value $a_i p_i$ and each unit lost value $a_i d_i$, with positive $p_i,d_i$. As the network varies, the quotient of total gain value by total loss value, excluding unchanged states, runs through exactly

$$
\left(\min_{K_i>K_j}\frac{p_j}{d_i},\quad
      \max_{K_i>K_j}\frac{p_jK_i}{d_iK_j}\right).
$$

If the index set of pairs is empty, the range is empty. Even complete reversible networks attain every interior value. Individual pairs can miss an entire subinterval.

The [technical notes](writeup/main.md) also give an inverse theorem for prescribed states, universal inequalities for *signed* prices, an equality criterion, a strict comparison theorem and an explicit three-site example. The [source model](https://arxiv.org/pdf/2103.13144#page=11) motivates the questions. [Gorban's local equivalence theorem](https://arxiv.org/pdf/1205.2052#page=8) already supplies the underlying reversible velocity equivalence. This study resolves the two-price questions formulated here. Priority is unverified.

## Checking the study

Run these commands from the repository root.

```sh
python -B tools/verify_study.py studies/logistic-patch-redistribution
python -B tools/validate_repo.py --strict-clean
```

[Main](lean/Main.lean) imports the development and proves the aggregate comparisons and example. [Range](lean/Range.lean) contains `Patch.attainable_ratios` and `Patch.full_ratios`. [Audit](lean/Audit.lean) lists the declarations and proof dependencies. [Verification](verification/verification.txt), [audit output](verification/audit.txt), [independent check](verification/nanoda.json) and [hashes](verification/SHA256SUMS.txt) are included.
