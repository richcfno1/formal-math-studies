# Minimax noisy sensing for two-sided network obstacles

Suppose the loads $f$ on a network are unknown. A sensor reports one load with a known deterministic error bound. Which $k$ sensors best predict a node's equilibrium **after propagation and clipping**? Can the next sensor use the earlier readings to improve the worst case?

Let $K\ge0$ have $Kw<w$ for some strictly positive vector $w$. Write $S_{l,u}(f)$ for the unique fixed point of $x=\min(u,\max(l,f+Kx))$. The unknown equilibrium is $S_{-W,W}(f)$, with $|f|\le a$. A query at $i$ reads $y_i$ with $|y_i-f_i|\le d_i$.

For an observed set $B$, put $r_i(B)=\min(a_i,d_i)$ on $B$ and $r_i(B)=a_i$ elsewhere. The answer at a target $t$ is

$$
\boxed{\min_{|B|\le k} S_{0,W}(r(B))_t.}
$$

An optimal fixed design followed by the midpoint of two equilibrium solves attains this error. The lower bound holds for arbitrary deterministic decision trees with real-valued branches. A single vector-valued theorem covers weighted total errors and simultaneous tolerances.

### What the formula gives

* The signed change in an arbitrary box has an exact upper envelope, attained at a common base load for all coordinates and shocks.
* For a single target, an optimal design comes from pricing sensors under a stopping policy. A family of scalar cutoffs certifies a matching lower bound. Every optimal adaptive rule has a zero-response path that obeys the price ordering for each policy touching the optimum.
* The benefit of one more sensor increases with the set already observed. A five-node example rules out every uniform positive approximation factor for greedy **error reduction**.
* Even a two-layer network with $K^2=0$ can encode the problem of selecting $k$ vertices to induce the largest number of edges.

[Technical note](writeup/main.md) · [Minimax theorem](lean/Minimax.lean) · [Design and duality](lean/Duality.lean) · [Counterexample](lean/Greedy.lean) · [Hyperedge reduction](lean/Coverage.lean) · [Audit](lean/Audit.lean)

### Scope and reproduction

The study poses a recovery problem for the saturated network model of [Massai, Como and Fagnani](https://arxiv.org/abs/1912.04815). For reversible interactions, the equilibrium also uniquely minimizes a constrained quadratic energy. There is no distributional model for the errors. Repeating a query reads the same stored value. The proofs allow zero widths and noiseless or uninformative sensors. Priority is unverified.

Run these commands from the repository root.

```sh
python -B studies/obstacle-preview/scripts/finite.py
python -B studies/obstacle-preview/scripts/design.py
python -B tools/verify_study.py studies/obstacle-preview
python -B tools/validate_repo.py --strict-clean
```

Both Python scripts use only the standard library and rational arithmetic. The Lean proof reads no experimental results.
