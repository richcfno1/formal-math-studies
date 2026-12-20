"""A direct check of the even-step constructions, without Lean or external packages."""
from itertools import product


def tile(j):
    def word(s):
        w = [int(s[(i - 2 * j) % 5]) for i in range(5)]
        return tuple(3 - t if j % 2 and t else t for t in w)

    return word("12000"), word("00102")


def col(s, t):
    return tuple(map(int, s)), tuple(map(int, t))


def demand(y):
    return tuple(0 if y[i] else 3 ^ (y[i - 1] | y[(i + 1) % 5]) for i in range(5))


def size(v):
    return sum(i.bit_count() for i in v)


def seen(a, c, b):
    x, y = c
    return all(x[i] or (a[0][i] | y[i] | b[0][i]) == 3 for i in range(5))


def tables():
    ideals = {(demand(y), y) for y in product(range(4), repeat=5)
              if size(y) == size(demand(y)) == 2}
    assert len(ideals) == 10 and ideals == {tile(i) for i in range(10)}
    triples = {(a, b, c) for a, b, c in product(range(10), repeat=3)
               if seen(tile(a), tile(b), tile(c))}
    assert triples == {((j - e) % 10, j, (j + e) % 10)
                       for j in range(10) for e in (-1, 1)}
    print("10 tight columns and 20 ordered triples.")


def coloring(k):
    e, z = {
        0: (-1, col("02310", "10002")),
        2: (1, tile(1)),
        4: (1, col("02310", "10002")),
        6: (1, col("21210", "00201")),
        8: (-1, tile(3)),
    }[k % 10]
    t = [tile(i * e) for i in range(k - 1)] + [z]
    return [[t[i][j][r] for r in range(5) for i in range(k)] for j in range(2)]


def check(k):
    t = coloring(k)
    n = 5 * k
    edges = set()
    for i in range(n):
        for a, b in [(i, (i + 1) % n), (i, n + i), (n + i, n + (i + k) % n)]:
            edges.add(tuple(sorted((a, b))))
    assert len(edges) == 3 * n
    z = t[0] + t[1]
    seen = [0] * (2 * n)
    for a, b in edges:
        seen[a] |= z[b]
        seen[b] |= z[a]
    assert all(v or s == 3 for v, s in zip(z, seen))
    w = size(z)
    assert w == 4 * k + (0 if k % 10 in (2, 8) else 2)
    if k <= 10:
        print("k =", k, "weight =", w, *("".join(map(str, a)) for a in t))


if __name__ == "__main__":
    tables()
    for k in range(4, 1001, 2):
        check(k)
    print("499 constructions checked on the original graph.")
