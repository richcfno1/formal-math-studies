"""Exact independent checks of two-color extremizers, using only the definition of F5."""
from itertools import combinations
from math import comb


def hypergraph(n):
    triples = list(combinations(range(n), 3))
    bits = {frozenset(t): 1 << j for j, t in enumerate(triples)}
    forbidden = set()
    for five in combinations(range(n), 5):
        for a, b in combinations(five, 2):
            rest = set(five) - {a, b}
            for c, d in combinations(rest, 2):
                forbidden.add(bits[frozenset([a, b, c])] |
                              bits[frozenset([a, b, d])] | bits[frozenset(rest)])
    assert len(forbidden) == comb(n, 5) * 30
    stars = {sum(bits[t] for t in bits if v in t) for v in range(n)}
    assert all(s & f != f for s in stars for f in forbidden)
    return len(bits), forbidden, stars


def check(n):
    m, rules, stars = hypergraph(n)
    full = (1 << m) - 1
    best, winners = 0, set()
    for support in range(full + 1):
        cap = support.bit_count() * 2
        if cap < best:
            continue
        # Every triple of a contained F5 must be single, in the same color.
        # This is attained simultaneously by giving them all the first color
        # and doubling every unrestricted triple in this support.
        singles = 0
        for f in rules:
            if f & support == f:
                singles |= f
                if cap - singles.bit_count() < best:
                    break
        else:
            score = cap - singles.bit_count()
            if score > best:
                best, winners = score, set()
            winners.add((support, singles))
    expected = {(s, 0) for s in stars}
    if n == 6:
        expected.add((full, full))
        connected = 1
        while True:
            old = connected
            for f in rules:
                if f & connected:
                    connected |= f
            if old == connected:
                break
        assert connected == full
    assert winners == expected and best == 2 * comb(n - 1, 2)
    print(n, "vertices,", 1 << m, "supports,", len(rules), "F5 copies, maximum", best,
          "on", len(winners), "supports.")


if __name__ == "__main__":
    check(5)
    check(6)
    for n in range(4, 10):
        m, _, stars = hypergraph(n)
        p = n // 3 + 1
        bound = max(m, p * (n // 3) * ((n + 1) // 3) * ((n + 2) // 3))
        score = p * next(iter(stars)).bit_count()
        assert score > bound
        print("n =", n, "p =", p, "star total", score, ">", bound)
