"""Adversarial enumeration on ranked binary trees. Standard Python only."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, factorial, prod


def generate(forest):
    """A leaf is (1, 0). Positive internal ranks are globally unique."""
    if len(forest) == 1:
        yield (), ()
        return
    choices = set(combinations(forest, 2))
    t = 1 + max(r for _, r in forest)
    for u, v in sorted(choices):
        a, x = u
        b, y = v
        next_forest = list(forest)
        next_forest.remove(u)
        next_forest.remove(v)
        next_forest.append((a + b, t))
        for sizes, record in generate(sorted(next_forest)):
            yield ((a, b),) + sizes, (tuple(sorted((x, y))),) + record


def matrix(record):
    """Recover a distance matrix using only chronological child identifiers."""
    n = 1 + sum(len(group) - 1 for group in record)
    d = [[0] * n for _ in range(n)]
    live = {}
    leaves = iter(range(n))
    for i, group in enumerate(record, start=1):
        blocks = [live.pop(x) if x else [next(leaves)] for x in group]
        for left, right in combinations(blocks, 2):
            for u, v in product(left, right):
                d[u][v] = d[v][u] = i
        live[i] = sum(blocks, [])
    assert sorted(live[len(record)]) == list(range(n))
    return d


def observed(d):
    pair = Counter(y for row in d for y in row)
    support = set()
    for row in d:
        support.update(combinations(sorted(set(row) - {0}), 2))
    return tuple(sorted(pair.items())), frozenset(support)


def actual_jumps(d):
    n = len(d)
    pairs = Counter(y for row in d for y in row)
    triples = Counter(max(d[x][y], d[x][z], d[y][z])
                      for x, y, z in product(range(n), repeat=3))
    return tuple((pairs[i], triples[i]) for i in range(1, n))


def product_rule(sizes, n):
    alive = Counter({1: n})
    total = 1
    for a, b in sizes:
        if a == b:
            if a > 1:
                total *= comb(alive[a], 2)
        else:
            if a > 1:
                total *= alive[a]
            total *= alive[b]
        alive[a] -= 1
        alive[b] -= 1
        assert alive[a] >= 0 and alive[b] >= 0
        alive[a + b] += 1
    assert +alive == Counter({n: 1})
    return total


def blocked(sizes):
    used = set()
    for a, b in sizes:
        if a + b in used:
            return True
        used.update((a, b))
    return False


def check(n):
    schedules = {}
    hist = Counter()
    triples = {}
    recovered = {}
    for sizes, record in generate([(1, 0)] * n):
        assert record not in schedules
        schedules[record] = sizes
        hist[sizes] += 1
        d = matrix(record)
        signature = actual_jumps(d)
        assert signature == tuple((2 * a * b, 3 * a * b * (a + b)) for a, b in sizes)
        assert triples.setdefault(signature, sizes) == sizes
        assert observed(d) not in recovered
        recovered[observed(d)] = record
    extremum = defaultdict(int)
    for sizes, count in hist.items():
        assert product_rule(sizes, n) == count
        extremum[tuple(sorted(sizes))] = max(extremum[tuple(sorted(sizes))], count)
    for sizes, count in hist.items():
        cap = extremum[tuple(sorted(sizes))]
        outputs = Counter(a + b for a, b in sizes)
        ties = sum(1 for a, b in sizes if a == b and a != 1)
        assert cap * 2 ** ties == prod(factorial(c) for c in outputs.values())
        assert (count == cap) == (not blocked(sizes))
        assert hist[tuple(sorted(sizes, key=sum))] == cap
    assert max(hist.values()) <= factorial(n - 2)
    assert max(hist.values()) * 16 ** n >= factorial(n)
    return len(schedules), len(hist), max(hist.values())


def generate_multifurcations(forest):
    """Arbitrary branching degrees and a single merger at each rank."""
    if len(forest) == 1:
        yield ()
        return
    for arity in range(2, len(forest) + 1):
        for group in sorted(set(combinations(forest, arity))):
            rest = list(forest)
            for x in group:
                rest.remove(x)
            rest.append(1 + max(forest))
            for tail in generate_multifurcations(rest):
                yield (group,) + tail


def check_multifurcations(n):
    seen = set()
    for record in generate_multifurcations([0] * n):
        data = observed(matrix(record))
        assert data not in seen
        seen.add(data)
    return len(seen)


def repeated_heights():
    """The unique branching ball condition matters for reconstruction."""
    def example(cherries):
        return [[0 if x == y else
                 1 if x // 2 == y // 2 and x // 2 in cherries else
                 2 if x // 4 == y // 4 else 3 for x in range(8)] for y in range(8)]

    def joint(d):
        return Counter((a, b) for row in d for a, b in product(row, repeat=2))

    def cherry_counts(d):
        return sorted(sum(row.count(1) for row in d[i:i+4]) // 2 for i in (0, 4))

    a = example({0, 1})
    b = example({0, 2})
    assert joint(a) == joint(b)
    assert cherry_counts(a) == [0, 2] and cherry_counts(b) == [1, 1]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("leaves, histories, marginal laws, largest fiber")
    for n in range(2, 10):
        print(n, *check(n))
    print("All branching degrees, counts for two through eight leaves")
    print(*(check_multifurcations(n) for n in range(2, 9)))
    repeated_heights()
