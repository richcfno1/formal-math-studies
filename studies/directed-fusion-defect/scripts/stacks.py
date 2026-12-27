"""Exact three-vertex tests of the uncertain composition criterion."""
from fractions import Fraction as Q
from random import Random

from check import N, pairs, margin, prox


def total(graphs):
    return {e: sum(g[e] for g in graphs) for e in pairs}


def offset(biases):
    return [sum(b[i] for b in biases) for i in N]


def preimage(m, g, p):
    return [p[a] + Q(sum(g[a, b] for b in N if p[a] > p[b]) -
                     sum(g[b, a] for b in N if p[b] > p[a]), m[a]) for a in N]


def test(rng, case):
    n = rng.randint(2, 5)
    m = [rng.randint(1, 3) for i in N]
    lo, hi, cap = [], [], []
    for _ in range(n):
        # A balanced dense regime interspersed with sparse and uneven layers.
        if case % 3 == 0:
            base = rng.randint(2, 12)
            g = {(i, j): m[i]*m[j]*base for i, j in pairs}
        else:
            g = {e: rng.choice([0, 0, 1, 3, 7]) for e in pairs}
        lo.append(g)
        hi.append({e: g[e] + rng.randint(0, 2) for e in pairs})
        cap.append([rng.randint(0, 2) for i in N])
    weights = [{e: rng.randint(l[e], h[e]) for e in pairs} for l, h in zip(lo, hi)]
    bias = [[rng.randint(-v, v) for v in c] for c in cap]
    datum = [rng.randint(-80, 80) for i in N]
    safe = True
    for a in reversed(range(n)):
        for i, j in pairs:
            if not hi[a][i, j] + hi[a][j, i]:
                continue
            tail = [{(r, s): (h if r == j or s == i else l)[r, s] for r, s in pairs}
                    for l, h in zip(lo[a+1:], hi[a+1:])]
            g = total(tail)
            e = offset(cap[a+1:])
            gap = (e[i]+e[j]-margin(m, g, i, j))/2
            if gap <= 0:
                continue
            safe = False
            weights[a] = hi[a]
            weights[a+1:] = tail
            for b in range(a+1, n):
                bias[b][i], bias[b][j] = cap[b][i], -cap[b][j]
            k, = set(N) - {i, j}
            z = [0]*len(N)
            z[i] = gap
            z[k] = (-1 if Q(g[i, k], m[i])-Q(g[j, k], m[j]) <=
                    Q(g[k, j], m[j])-Q(g[k, i], m[i]) else gap+1)
            x = [v-b for v, b in zip(preimage(m, g, z), offset(bias[a+1:]))]
            assert x[i] < x[j]
            datum = x
            for t in reversed(range(a+1)):
                datum = [v-b for v, b in zip(preimage(m, weights[t], datum), bias[t])]
            break
        if not safe:
            break
    joint = prox(m, total(weights), [x+b for x, b in zip(datum, offset(bias))])
    output = datum
    for g, noise in zip(weights, bias):
        output = prox(m, g, [x+b for x, b in zip(output, noise)])
    assert (output == joint) == safe
    if not safe:
        assert output == z
    return safe


if __name__ == "__main__":
    rng = Random(48163)
    successes = sum(test(rng, case) for case in range(900))
    print("Sampled agreements", successes, "certified failures", 900-successes)
