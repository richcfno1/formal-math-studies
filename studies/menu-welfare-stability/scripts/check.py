"""Rational attacks on product, regret and sharpness formulas."""

from fractions import Fraction as F
from math import prod
from random import Random


def schedule(ratios, b, raw):
    a = 1 - b
    p = [F(1)]
    pref = [F(1)]
    for r in ratios:
        p.append(p[-1]*r)
        pref.append(pref[-1]*(a+b*r))
    value = b*pref[-1]/(pref[-1]-a)
    if raw:
        w = [x/sum(raw) for x in raw]
    else:
        w = [value*ratios[0]/pref[1]]
        for i in range(1, len(ratios)):
            w.append(value*a*(ratios[i]-1)/pref[i+1])
    assert min(w) >= 0 and sum(w) == 1
    # Compute left limits directly, including zero-probability cuts.
    score = [sum(m*(b+a*x/v) for x, m in zip(p, w) if x < v) for v in p[1:]]
    R = min(score)
    assert R <= value and (raw or R == value)
    penalty = b*pref[-1]*(score[-1]-R)
    penalty += a*b*sum(pref[i]*(r-1)*(score[i]-R)
                       for i, r in enumerate(ratios))
    assert penalty == (value-R)*(pref[-1]-a)
    return R, pref[-1]


def prefix():
    # Direct two-cut attack using a fine mesh around the equalizer.
    delta = F(1, 700)
    step = delta/3
    for i in range(-20, 50):
        u = i*step
        w = F(6, 7) + u
        limits = [w*F(3, 4), F(1, 2) + (2-w)/8]
        feasible = min(limits) >= F(9, 14) - delta
        assert feasible == (-4 <= i <= 24)


def checks():
    prefix()
    rng = Random(151122)
    count = 0
    for n in (1, 2, 3, 5, 10, 20):
        for g in (F(101, 100), F(3, 2), F(3)):
            for b in (F(1, 1000), F(1, 2), F(999, 1000)):
                best, base = schedule([g]*n, b, None)
                for _ in range(15):
                    ratios = [g]*n
                    for j in range(1, n):
                        f = 1 + (g-1)*F(rng.randrange(100), 100)
                        ratios[j] /= f
                        ratios[0] *= f
                    for raw in (None, [F(1)] + [F(rng.randrange(9)) for _ in ratios[1:]]):
                        v, d = schedule(ratios, b, raw)
                        assert v <= best and d >= base
                        assert (v == best) == (d == base and (not raw or n == 1))
                        count += 1
                if n > 1:
                    t = (g-1)/10**6
                    rs = [g+t, g*g/(g+t)] + [g]*(n-2)
                    v, d = schedule(rs, b, None)
                    assert d-base == (1-b)*b*t*t/(g+t)*(1-b+b*g)**(n-2)
                    assert v < best
    print("Passed", count, "rational schedules and two-gap perturbation checks.")


if __name__ == "__main__":
    checks()
