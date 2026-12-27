"""Exact finite stress tests for the reserve envelope. Run without -O.

This uses direct residual updates and a separate sorted-prefix implementation
of the envelope. No input from these checks enters the Lean proofs.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

RNG = Random(1277)


def mass(x):
    return sum(x, Q(0))


def prefixes(a):
    s = [Q(0)]
    for x in a:
        s.append(s[-1] + x)
    return s


def deficit(a, t):
    return mass(max(0, t - z) for z in a)


def envelope(a, beta):
    """Largest cut candidates from sorted prefixes, with arbitrary signed a."""
    n = len(a)
    quotas = prefixes(beta)
    p = prefixes(sorted(a))
    s = [0]*n + [p[n] - quotas[n]]
    knots = [None]*n
    for k in reversed(range(n)):
        level = max((s[k+1] + quotas[k] - p[j]) / (k+1-j) for j in range(k+1))
        knots[k] = level
        s[k] = s[k+1] - level
    assert s[0] == 0 and knots == sorted(knots)
    return s, knots


def fill(x, eligible, work):
    """Lower the highest residuals until the work is exhausted."""
    x = x[:]
    while work:
        top = max(x[i] for i in eligible)
        users = [i for i in eligible if x[i] == top]
        step = min([work / len(users)] + [top - x[i] for i in eligible if x[i] < top])
        for i in users:
            x[i] -= step
        work -= len(users)*step
    return x


def replay(a, history):
    x = a[:]
    for eligible, q in history:
        x = fill(x, eligible, q)
    return x


def stream(beta):
    # An explicit integral choice of an offline machine for every fragment
    # gives the quota certificate, with independently selected eligible sets.
    out = []
    for i, q in enumerate(beta):
        for ratio in (Q(1, 4), Q(3, 4)):
            eligible = {i} | {j for j in range(len(beta)) if RNG.randrange(3)}
            out.append((eligible, ratio*q))
    RNG.shuffle(out)
    return out


def ladder(a, beta, use_water):
    # The alternative scheduler flips a single fair coin before the run.
    # Given that seed its two policies follow opposite index preferences.
    states = [a[:], a[:]]
    active = set(range(len(a)))
    history = []
    for q in reversed(beta):
        history.append((active.copy(), q))
        for seed, x in enumerate(states):
            if use_water:
                states[seed] = fill(x, active, q)
            else:
                order = sorted(active, reverse=bool(seed))
                total = sum(range(1, len(active)+1))
                for rank, i in enumerate(order, 1):
                    x[i] -= rank*q/total
        active.remove(max(active, key=lambda i: states[0][i] + states[1][i]))
    return history, states


def at_level(a, knots, i):
    n = len(a)
    pre = (mass(a) if i + 1 == n else
           (i + 1)*knots[i+1] - deficit(a, knots[i+1]))
    return pre - ((i + 1)*knots[i] - deficit(a, knots[i]))


def check(a, beta):
    n = len(a)
    s, knots = envelope(a, beta)
    assert [at_level(a, knots, i) for i in range(n)] == beta
    harmonic = mass(q/(j+1) for j, q in enumerate(beta))
    defect = mass(deficit(a, knots[k])/(k*(k+1)) for k in range(1, n))
    assert s[1] == mass(a)/n - harmonic - defect
    assert (defect == 0) == (min(a) >= (mass(a)-beta[-1])/n)
    arbitrary = replay(a, stream(beta))
    assert all(u >= v for u, v in zip(prefixes(sorted(arbitrary)), s))
    first, (x, _) = ladder(a, beta, True)
    assert replay(a, first) == x
    assert sorted(x) == knots
    _, (x, y) = ladder(a, beta, False)
    mean = [(u + v)/2 for u, v in zip(x, y)]
    assert all(u <= v for u, v in zip(prefixes(sorted(mean)), s))
    for t in knots + [Q(-1), Q(0), Q(1)]:
        requested = max(k*t - s[k] for k in range(n+1))
        assert deficit(arbitrary, t) <= requested
        assert requested == deficit(knots, t)
        assert requested <= deficit(mean, t) <= (deficit(x, t)+deficit(y, t))/2


def design_check(n, beta):
    l = [Q(RNG.randrange(-5, 3)) for _ in range(n)]
    u = [z + RNG.randrange(1, 9) for z in l]
    w = Q(RNG.randrange(-6, 11), 2)
    a = [max(lo, min(w, hi)) for lo, hi in zip(l, u)]
    s, knots = envelope(a, beta)
    lower = max((t for t in knots if t <= w), default=None)
    upper = min((t for t in knots if t >= w), default=None)
    for _ in range(n):
        i, j = RNG.randrange(n), RNG.randrange(n)
        x = a[:]
        move = min(u[i] - x[i], x[j] - l[j])
        x[i] += move
        x[j] -= move
        z, _ = envelope(x, beta)
        assert all(h <= k for h, k in zip(z, s))
        ok = (lower is None or all(v >= min(lower, hi) for v, hi in zip(x, u)))
        ok &= upper is None or all(v <= max(upper, lo) for v, lo in zip(x, l))
        assert (s == z) == ok


def blind_check():
    for j in range(31):
        spread = Q(j, 3)
        a = [Q(0), 10-spread, 10+spread]
        for c in [Q(i, 5) for i in range(1, 121)] + [Q(20, 3)]:
            s, _ = envelope(a, [c]*3)
            baseline = min(-c, (40-11*c)/6, (20-7*c)/4)
            assert s[1] == min(baseline, (10-spread-3*c)/2)
            if spread <= Q(10, 3):
                assert s[1] == baseline
            if c == Q(20, 3):
                assert s[1] == (-10-max(spread, Q(10, 3)))/2


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions.")
    exhaustive = 0
    for n in range(1, 4):
        for a in product(map(Q, (-1, 0, 2, 4)), repeat=n):
            for beta in product(map(Q, (0, 1, 3)), repeat=n):
                if list(beta) == sorted(beta, reverse=True):
                    check(list(a), list(beta))
                    exhaustive += 1
    print(f"PASS: {exhaustive} small reserve and quota combinations")
    for n in range(1, 12):
        for _ in range(30):
            a = [Q(RNG.randrange(-10, 20)) for _ in range(n)]
            beta = sorted([Q(RNG.randrange(0, 20)) for _ in range(n)], reverse=True)
            check(a, beta)
            design_check(n, beta)
    print("PASS: 330 random scheduling and provisioning cases")
    blind_check()
    print("PASS: 3751 exact observations in the three-machine family")


if __name__ == "__main__":
    main()
