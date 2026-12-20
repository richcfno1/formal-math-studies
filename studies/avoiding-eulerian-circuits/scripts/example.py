"""Independent comparison with explicit Euler tour enumeration.

python -B example.py             # all nondecreasing quadruples in [2,10]
python -B example.py 2 5 4 5     # also print a pair from every possible start
"""
from itertools import combinations, combinations_with_replacement
import sys


def graph(lengths):
    adj = {0: {}, 1: {}}
    paths = []
    k = 0
    for d in lengths:
        row = [0] + list(range(len(adj), len(adj)+d-1)) + [1]
        paths.append(row)
        for x, y in zip(row, row[1:]):
            adj.setdefault(x, {})[y] = 1 << k
            adj.setdefault(y, {})[x] = 1 << k
            k += 1
    assert k == sum(lengths) == len(adj)+2
    return adj, paths


def tours(adj, start, m):
    path = [start]

    def extend(x, unused):
        if not unused:
            assert x == start
            yield tuple(path)
        for y, bit in adj[x].items():
            if unused & bit:
                path.append(y)
                yield from extend(y, unused ^ bit)
                path.pop()
    yield from extend(start, (1 << m)-1)


def pair(adj, all_tours):
    for f, g in combinations(all_tours, 2):
        if all(x != y and x not in adj[y] for x, y in zip(f[1:-1], g[1:-1])):
            return f, g
    return None


def interior(L, d, x):
    m = sum(L)
    x, y = sorted([x, L[d]-x])
    return 2*y+2 <= m and any(i != d and 2*(x+a)+2 <= m and abs(x+a-y) >= 2
                                for i, a in enumerate(L))


def criterion(L):
    m = sum(L)
    if max(L)-min(L) < 2 or 2*max(L) > m:
        return False
    for d, D in enumerate(L):
        h = min(a for i, a in enumerate(L) if i != d)
        for z in (h-1, h, h+1):
            if z+2 <= D and (D-z) % 2 == 0:
                if not any(i != d and D+2*a+2 <= m+z and abs(a-z) >= 2
                           for i, a in enumerate(L)):
                    return False
    return True


def check(L, output=False):
    adj, paths = graph(L)
    valid, count = [], 0
    for s in adj:
        circuits = list(tours(adj, s, sum(L)))
        count += len(circuits)
        result = pair(adj, circuits)
        valid.append(bool(result))
        if result and output:
            print(s, result)
        elif output:
            print(s, "none")
    for d, row in enumerate(paths):
        for x in range(1, len(row)-1):
            assert valid[row[x]] == interior(L, d, x), (L, row, x)
    assert all(valid) == criterion(L), L
    return len(adj), count, int(all(valid))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Disable Python optimization to run checks")
    if len(sys.argv) == 5:
        lengths = tuple(map(int, sys.argv[1:]))
        assert min(lengths) >= 2
        print("vertices, rooted circuits, doubly Eulerian (1/0)", check(lengths, True))
    else:
        tests = [check(L) for L in combinations_with_replacement(range(2, 11), 4)]
        print("quadruples, starts, rooted circuits, positive cases")
        print(len(tests), *map(sum, zip(*tests)))
        print("non-bipartite examples of order 14")
        for L in combinations_with_replacement(range(2, 11), 4):
            if sum(L) == 16 and len({d % 2 for d in L}) == 2 and criterion(L):
                print(L)
        print("PASS. Every rooted interior test and every classification matched.")
