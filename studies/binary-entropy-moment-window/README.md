# Sharp entropy and alphabet budgets under posterior moment constraints

Suppose the prior probability of a bit is $a$, with $0<a<1$. An observer sees a finite signal. Its posterior probability $P$ has mean $a$ and known variance $v$ in $(0,a(1-a))$. A second bit is obtained by flipping the first independently with probability $e\ne 1/2$.

**How many signal values does it take to attain the least conditional entropy of the second bit?** Write $b=1-a$. Two suffice exactly when

$$
2v\le \max\{a(b-a), b(a-b)\}.
$$

Otherwise three are necessary and sufficient. The transition and the extremal posterior laws are independent of the flip probability, including the noiseless case.

For example, at prior $1/4$ the transition occurs at variance $1/16$. At variance $1/32$ the minimizing posterior takes values $0,3/8$ with probabilities $1/3,2/3$. At variance $1/8$ the minimizer takes values $0,1/2,1$ with probabilities $5/8,1/4,1/8$. Both conclusions hold for every nonconstant symmetric channel.

## What is verified

* [Main.lean](lean/Main.lean) gives `Moment.fixed_skew`, `Moment.channel_frontier` and `Moment.posterior_channel`. The [technical note](writeup/main.md) lists the laws and every attainable interval. A finite posterior law is the primitive object. Its realization as a statistical experiment is explained in the note.
* With the third central moment also fixed, a binary signal can only attain the upper endpoint. Three values fill the entire interval, even for restricted posterior windows and asymmetric affine readouts.
* With the third moment free, both boundary functions have unique optimizing third moments. For symmetric readouts the formulas are explicit. There is a quantitative entropy cost for mass away from each optimal support.
* The development treats zero and one by continuity. It assumes positive variance below the endpoint maximum and excludes a constant readout. Zero weights are allowed. An alphabet budget counts available labels and includes smaller alphabets.

## Context

[Ordentlich and Shayevitz, Lemma 1](https://arxiv.org/pdf/1506.00253#page=2) give a lower bound in terms of mean square estimation error. Its three-point equality law can be infeasible at a specified prior. The question here asks for the exact constrained intervals and the cost of a two-label restriction. Principal representations for fixed moments are classical. See [Dette and Schorning, Lemma 2.1](https://arxiv.org/pdf/1306.4872). The [search record](metadata.json) describes the scope of the comparison. These technical notes carry no priority or peer-review claim.

## Reproduce

Run from the repository root with Lean 4.37.1, the pinned Mathlib revision and Python.

```sh
python -B studies/binary-entropy-moment-window/scripts/check.py
python -B tools/verify_study.py studies/binary-entropy-moment-window
python -B tools/validate_repo.py --strict-clean
```

The [finite checks](scripts/check.py) use rational moments and floating-point entropy with tolerance $10^{-10}$. They supply no proof inputs. See the [axiom audit](lean/Audit.lean), [replay log](verification/verification.txt) and [Nanoda record](verification/nanoda.json).
