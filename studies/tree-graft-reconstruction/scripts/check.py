"""Exact finite experiments for both signs of the coupling inequalities.

All distances in a refined tree are integers measured in subdivision steps.
The weighted thresholds themselves are fractions. No numerical solvers.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, permutations
from random import Random


TREES = (
    ((0, 1), (1, 2), (2, 3), (3, 4)),
    ((0, 1), (0, 2), (0, 3), (0, 4)),
    ((0, 1), (0, 2), (0, 3), (3, 4), (3, 5)),
)


@lru_cache(None)
def distances(edges, scale=1):
    n = len(edges)+1
    graph = [[] for _ in range(n)]
    for u, v in edges:
        for k in range(scale):
            if k+1 == scale:
                y = v
            else:
                y = len(graph)
                graph.append([])
            graph[u].append(y)
            graph[y].append(u)
            u = y
    d = []
    for x in range(len(graph)):
        row = [-1]*len(graph)
        row[x] = 0
        queue = [x]
        for u in queue:
            for v in graph[u]:
                if row[v] < 0:
                    row[v] = row[u]+1
                    queue.append(v)
        assert min(row) == 0
        d.append(row)
    return d


def profiles(rng, n, count, width):
    def cell():
        return rng.randrange(n), rng.randrange(5), rng.randint(1, 3)

    return [[cell() for _ in range(width)] for _ in range(count)]


def height(d, cells, t, scale):
    caps = [(a, int((c+t*w)*scale)) for a, c, w in cells]
    f = [min(c-row[a] for a, c in caps) for row in d]
    p = max(range(len(f)), key=f.__getitem__)
    # The entire signed roof is a cone, including negative levels.
    assert all(v+d[p][i] == f[p] for i, v in enumerate(f))
    return f, p


def lower_brute(edges, cells, demand, s, t):
    scale = 2*t.denominator
    d = distances(edges, scale)
    (f, p), (g, q) = [height(d, a, t, scale) for a in cells]
    left = [(i, y) for i, y in enumerate(f) if y >= 0]
    right = [(i, y) for i, y in enumerate(g) if y >= 0]
    if not left or not right:
        return False
    best = max(d[i][j]+y+z for i, y in left for j, z in right)
    assert best == d[p][q]+f[p]+g[q]
    return best >= (demand-t*s)*scale


def lower_price(d, cells, demand, s):
    h = Q(0)
    for group in cells:
        for (i, a, u), (j, b, v) in product(group, repeat=2):
            h = max(h, Q(d[i][j]-a-b, u+v))
    for i, j in product(cells[0], repeat=2):
        for k, l in product(cells[1], repeat=2):
            rhs = demand+d[i[0]][j[0]]+d[k[0]][l[0]]
            def term(a, b, c, e):
                return Q(rhs-a[1]-c[1]-d[b[0]][e[0]], a[2]+c[2]+s)
            h = max(h, min(term(i, j, k, l), term(i, j, l, k),
                           term(j, i, k, l), term(j, i, l, k)))
    return h


def check_lower():
    rng = Random(17)
    total = positive = 0
    for edges in TREES:
        d = distances(edges)
        for _ in range(80):
            caps = profiles(rng, len(d), 2, 3)
            demand = rng.randint(0, 8)
            s = rng.randint(0, 2)
            t = lower_price(d, caps, demand, s)
            assert lower_brute(edges, caps, demand, s, t)
            if t > 0:
                assert not lower_brute(edges, caps, demand, s, t/2)
                positive += 1
            total += 1
    return total, positive


def budgets(rng, n):
    rows = [[(0, 0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i):
            rows[i][j] = rows[j][i] = (rng.randrange(4), rng.randrange(3))
    return rows


def enumerate_positions(edges, cells, budget, t):
    d = distances(edges, t.denominator)
    s = t.denominator
    v = range(len(cells))
    caps = [[(a, int((c+t*w)*s)) for a, c, w in row] for row in cells]
    b = [[int((x+t*y)*s) for x, y in row] for row in budget]
    inside = [[i for i, row in enumerate(d) if all(row[a] <= c for a, c in group)]
              for group in caps]
    return [p for p in product(*inside)
            if all(d[p[i]][p[j]] <= b[i][j] for i in v for j in range(i))]


def closure(budget):
    x = [[b for b, _ in row] for row in budget]
    v = range(len(x))
    for k, i, j in product(v, repeat=3):
        x[i][j] = min(x[i][j], x[i][k]+x[k][j])
    return x


def check_mixed(d, cells, budget, positions):
    v = range(len(cells))
    m = closure(budget)
    feasible = all(d[a][b] <= x+y+m[i][j] for i, j in product(v, repeat=2)
                   for a, x, _ in cells[i] for b, y, _ in cells[j])
    assert bool(positions) == feasible
    if not feasible:
        return 0
    balls = []
    for i in v:
        dist = [min(c+m[i][j]-row[a] for j in v for a, c, _ in cells[j]) for row in d]
        balls.append({p for p, h in enumerate(dist) if h >= 0})
        assert balls[-1] == {p[i] for p in positions}
    tips = [i for i, row in enumerate(d) if row.count(1) == 1]
    for i, j in permutations(v, 2):
        actual = {(p[i], p[j]) for p in positions}
        assert actual == {(a, b) for a in balls[i] for b in balls[j] if d[a][b] <= m[i][j]}
        far = max(d[a][b] - min(d[a][x] for x in balls[i]) - min(d[b][x] for x in balls[j])
                  for a, b in product(tips, repeat=2))
        assert min(far, m[i][j]) == max(d[a][b] for a, b in actual)
    return len(cells)*(len(cells)-1)


def path_price(d, cells, budget):
    v = range(len(cells))
    def quote(i, j, b, rate):
        return max(Q(d[a][z]-x-y-b, p+q+rate)
                   for a, x, p in cells[i] for z, y, q in cells[j])

    simple = Q(0)
    for length in range(1, len(v)+1):
        for seq in permutations(v, length):
            fees = [budget[a][b] for a, b in zip(seq, seq[1:])]
            simple = max(simple, quote(seq[0], seq[-1],
                                       sum(x for x, _ in fees), sum(y for _, y in fees)))
    # Exact finite elimination, without using shortest paths or simple paths.
    opt = [[{e} for e in row] for row in budget]
    for k in v:
        opt = [[opt[i][j] | {(a+b, r+s) for a, r in opt[i][k] for b, s in opt[k][j]}
                for j in v] for i in v]
    best = max(quote(i, j, b, t) for i, j in product(v, repeat=2) for b, t in opt[i][j])
    assert max(best, 0) == simple
    return simple


def check_upper():
    rng = Random(19)
    total = positive = projections = 0
    for edges in TREES:
        d = distances(edges)
        for _ in range(90):
            cells = profiles(rng, len(d), 3, 2)
            b = budgets(rng, 3)
            zero = enumerate_positions(edges, cells, b, Q(0))
            projections += check_mixed(d, cells, b, zero)
            t = path_price(d, cells, b)
            assert (t == 0) == bool(zero)
            if t > 0:
                assert enumerate_positions(edges, cells, b, t)
                assert not enumerate_positions(edges, cells, b, t/2)
                positive += 1
            total += 1
    return total, positive, projections


if __name__ == "__main__":
    print("lower cases and positive prices", check_lower())
    print("upper cases, positive prices and endpoint projections", check_upper())
