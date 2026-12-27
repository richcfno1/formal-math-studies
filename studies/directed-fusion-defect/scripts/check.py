"""Exact prox oracle by ordered partitions, without dual flows."""
from fractions import Fraction as Q
from itertools import product
from random import Random

N = range(3)
pairs = [(i, j) for i in N for j in N if i != j]
orders = [r for r in product(N, repeat=len(N)) if set(r) == set(range(max(r)+1))]


def prox(m, g, y):
    candidates = []
    for rank in orders:
        # Solve the strictly convex restriction to each ordered partition.
        p = [0] * len(N)
        for level in range(max(rank) + 1):
            block = [i for i in N if rank[i] == level]
            bias = sum(g[i, j] * ((rank[i] == level) - (rank[j] == level))
                       for i, j in pairs if rank[i] > rank[j])
            v = Q(sum(m[i] * y[i] for i in block) - bias, sum(m[i] for i in block))
            for i in block:
                p[i] = v
        if all(p[i] <= p[j] for i, j in pairs if rank[i] < rank[j]):
            loss = sum(m[i] * (p[i]-y[i])**2 for i in N)
            energy = sum(g[i, j] * max(p[i]-p[j], 0) for i, j in pairs)
            candidates.append((loss + 2*energy, p))
    return min(candidates)[1]


def margin(m, g, i, j):
    return (Q(g[i, j], m[i]) + Q(g[i, j], m[j]) +
            sum(min(Q(g[i, k], m[i])-Q(g[j, k], m[j]),
                    Q(g[k, j], m[j])-Q(g[k, i], m[i])) for k in N if k not in (i, j)))


def plus(g, h):
    return {e: g[e] + h[e] for e in pairs}


def test(m, g, h, y):
    x = prox(m, g, y)
    z = prox(m, h, x)
    ok = True
    for i, j in pairs:
        d = margin(m, h, i, j)
        assert z[i]-z[j] <= max(0, x[i]-x[j]-d)
        if d < 0 and g[i, j]+g[j, i]:
            ok = False
            k, = set(N)-{i, j}
            t = [0]*len(N)
            t[i] = -d/2
            t[k] = (-1 if Q(h[i, k], m[i])-Q(h[j, k], m[j]) <=
                    Q(h[k, j], m[j])-Q(h[k, i], m[i]) else 1-d/2)

            def preimage(w, p):
                return [p[a] + Q(sum(w[a, b] for b in N if p[a] > p[b]) -
                                 sum(w[b, a] for b in N if p[b] > p[a]), m[a]) for a in N]

            v = preimage(h, t)
            u = preimage(g, v)
            assert v[i]-v[j] == d/2
            assert prox(m, g, u) == v and prox(m, h, v) == t
            assert prox(m, plus(g, h), u) != t
            break
    if ok:
        assert z == prox(m, plus(g, h), y)
    return ok


if __name__ == "__main__":
    rng = Random(29183)
    successes = 0
    for case in range(1000):
        mass = [rng.randint(1, 3) for _ in N]
        first = {e: rng.choice([0, 0, 0, 1, 3]) for e in pairs}
        second = {e: rng.randint(0, 6) for e in pairs}
        data = [rng.randint(-20, 20) for _ in N]
        successes += test(mass, first, second, data)
    print("Predicted compatible", successes, "certified counterexamples", 1000-successes)
