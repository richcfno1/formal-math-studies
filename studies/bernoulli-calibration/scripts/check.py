"""Exact independent tests with the standard library (Python 3.10+).

One oracle enumerates vertices in the full 2**n-state probability simplex.
A second solver eliminates variables in the compressed count-call system.
"""
from fractions import Fraction as F
from itertools import combinations
from random import Random


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def calls(n, law):
    return tuple(sum(max(s.bit_count()-j, 0)*x for s, x in law.items())
                 for j in range(n+1))


def margins(n, law):
    return tuple(sum(((s >> j) & 1)*x for s, x in law.items()) for j in range(n))


def solve(rows):
    """Gauss-Jordan elimination. Return None for singular systems."""
    a = [list(map(F, r)) for r in rows]
    for j in range(len(a)):
        i = next((i for i in range(j, len(a)) if a[i][j]), None)
        if i is None:
            return None
        a[i], a[j] = a[j], a[i]
        a[j] = [x/a[j][j] for x in a[j]]
        for i, r in enumerate(a):
            if i != j and r[j]:
                a[i] = [x-r[j]*y for x, y in zip(r, a[j])]
    return [r[-1] for r in a]


def vertices(p, extra):
    """Extra rows have coefficients on strikes 1,...,n-1."""
    n = len(p)
    out = set()
    states = range(1 << n)
    const = [([1]*len(states), F(1))]
    const += [([(s >> j) & 1 for s in states], t) for j, t in enumerate(p)]
    coeff = [([sum(a[j-1]*max(s.bit_count()-j, 0) for j in range(1, n))
               for s in states], b) for a, b in extra]
    for k in range(len(extra)+1):
        for active in combinations(coeff, k):
            eq = const + list(active)
            for support in combinations(states, len(eq)):
                x = solve([[a[i] for i in support]+[b] for a, b in eq])
                if x is None or min(x) < 0:
                    continue
                c = calls(n, dict(zip(support, x)))[1:n]
                if all(dot(a, c) <= b for a, b in extra):
                    out.add(c)
    return out


def rows(p, extra):
    """Use the strongest subset cut of each size."""
    n = len(p)
    mu = sum(p)
    u = sorted(p, reverse=True)
    out = []
    for j in range(1, n):
        a = tuple(F(i == j) for i in range(1, n))
        out.append((a, mu-sum(u[:j])))
        a = tuple(F(2*(i == j)-(abs(i-j) == 1)) for i in range(1, n))
        out.append((a, mu if j == 1 else F(0)))
    # First slope at least -1 and last at most 0.
    out += [(tuple(F(-(i == j)) for i in range(1, n)), b)
            for j, b in [(1, 1-mu), (n-1, F(0))]]
    return [(tuple(map(F, a)), F(b)) for a, b in out+extra]


def eliminate(d, system):
    """Return the greedy greatest extension, or None for infeasibility."""
    if d == 0:
        return [] if all(b >= 0 for _, b in system) else None
    up = [(a, b) for a, b in system if a[-1] > 0]
    lo = [(a, b) for a, b in system if a[-1] < 0]
    rem = {(a[:-1], b) for a, b in system if not a[-1]}
    for u, x in up:
        for l, y in lo:
            rem.add((tuple(u[-1]*a-l[-1]*b for a, b in zip(l[:-1], u[:-1])),
                     u[-1]*y-l[-1]*x))
    a = eliminate(d-1, rem)
    if a is None:
        return None
    a.append(min((y-dot(r[:-1], a))/r[-1] for r, y in up))
    assert all(dot(r, a) <= y for r, y in system)
    return a


def maximize(p, extra, cost):
    system = [((F(0),)+a, b) for a, b in rows(p, extra)]
    system.append(((F(1),)+tuple(-x for x in cost), F(0)))
    return eliminate(len(p), system)


def lift(p, c):
    """Reconstruct a joint law by assigning the first name to large counts."""
    if not p:
        assert c == (0,)
        return {0: F(1)}
    n = len(p)
    q = tuple(max(c[i]-p[0], c[i+1]) for i in range(n))
    reduced = lift(p[1:], q)
    freq = [sum(x for s, x in reduced.items() if s.bit_count() == j)
            for j in range(n)]
    used = [c[i]-q[i] for i in range(n)] + [F(0)]
    out = {}
    for s, mass in reduced.items():
        j = s.bit_count()
        r = (used[j]-used[j+1])/freq[j] if freq[j] else 0
        assert 0 <= r <= 1
        out[2*s], out[2*s+1] = mass*(1-r), mass*r
    assert sum(out.values()) == 1
    assert calls(n, out) == c and margins(n, out) == p
    return out


def check(p, extra):
    n = len(p)
    ref = vertices(p, extra)
    c = eliminate(n-1, rows(p, extra))
    assert bool(ref) == (c is not None)
    if not ref:
        return 0
    lift(p, (sum(p), *c, F(0)))
    top = tuple(max(a[j] for a in ref) for j in range(n-1))
    if all(sum(t > 0 for t in r) <= 1 for r, _ in extra):
        assert tuple(c) == top
    assert (top in ref) == all(dot(a, top) <= b for a, b in rows(p, extra))
    scores = [tuple(F(i == j) for i in range(1, n)) for j in range(1, n)]
    scores += [tuple(F((i == j)-(i == j+1)) for i in range(1, n))
               for j in range(n)]
    scores += [tuple(F(2*(-1)**i) for i in range(1, n)), (F(1),)*(n-1)]
    for a in scores:
        value, *y = maximize(p, extra, a)
        assert dot(y, a) == value == max(dot(a, z) for z in ref)
        lift(p, (sum(p), *y, F(0)))
    return len(scores)


def check_shortfall(n, law, alpha):
    # Compute the primal by sorting scenarios and cutting the last one.
    remaining = alpha
    total = F(0)
    for s in sorted(law, key=int.bit_count, reverse=True):
        selected = min(remaining, law[s])
        total += selected*s.bit_count()
        remaining -= selected
    assert not remaining
    assert total == min(alpha*j+x for j, x in enumerate(calls(n, law)))


def check_sharp(n):
    delta = F(1, 2*n+2)
    base = tuple(F(n-j, 2)-delta*j*(n-j) for j in range(n+1))
    raised = tuple(x+delta*(j == 1) for j, x in enumerate(base))
    p = (F(1, 2),)*n
    low = lift(p, base)
    high = lift(p, raised)
    gap = sum((high[s]-low[s])*s.bit_count()**2 for s in low)
    tv = sum(low[s]-high[s] for s in low if s.bit_count() == 1)
    assert gap == tv == 2*delta


def main():
    rng = Random(8013)
    count = comparisons = lifted = 0
    for n in [2, 3]:
        for _ in range(10):
            p = tuple(F(rng.randrange(11), 10) for _ in range(n))
            for k in range(3):
                extra = [(tuple(rng.randrange(-2, 3) for _ in range(n-1)),
                          F(rng.randrange(-5, 10), 10)) for _ in range(k)]
                comparisons += check(p, extra)
                count += 1
    p = (F(1, 2),)*3
    joint = [((1, 1), F(1))]
    v = vertices(p, joint)
    top = tuple(max(a[j] for a in v) for j in range(2))
    assert top == (F(5, 6), F(1, 3)) and top not in v
    comparisons += check(p, joint)
    print("Incompatible coordinate maxima", *top)
    coupled = [((1, 0), F(7, 10)), ((-1, 2), F(-1, 10))]
    comparisons += check(p, coupled)
    print("Calibrated common optimum", *eliminate(2, rows(p, coupled)))
    for n in range(2, 9):
        check_sharp(n)
        for _ in range(12):
            w = [rng.randrange(13) for _ in range(1 << n)]
            law = {s: F(k, sum(w)) for s, k in enumerate(w)}
            restored = lift(margins(n, law), calls(n, law))
            for alpha in (F(1, 100), F(1, 3), F(1, 2), F(1)):
                check_shortfall(n, restored, alpha)
            lifted += 1
    print(count+2, "feasibility checks,", comparisons, "exact price comparisons,",
          lifted, "additional joint lifts,",
          4*lifted, "shortfall comparisons and 7 sharpness examples")


if __name__ == "__main__":
    main()
