"""Independent finite tests for the factor language and both series expansions."""

from collections import Counter
from itertools import product
from math import comb


N = 17
LIMIT = 7
Z = (0,) * (N + 1)


def iterate(k, word):
    out = []
    for a in word:
        i, j = divmod(a, k)
        if j < k - 1:
            out.append(i * k)
        out.append(a + 1)
    return tuple(out)


def factors(word):
    return Counter(word[i:i + size]
                   for size in range(1, LIMIT + 1)
                   for i in range(len(word) + 1 - size))


def translate(word, offset):
    return tuple(a + offset for a in word)


def mul_d(c, k):
    return tuple(x - sum(c[max(0, n + 1 - k):n]) for n, x in enumerate(c))


def delay(c, d):
    return (d * (0,) + c)[:N + 1]


def minus(c, f):
    return tuple(x - y for x, y in zip(c, f))


def plus(c, f):
    return tuple(x + y for x, y in zip(c, f))


def hankel(c, start, r):
    """An r by r integer Hankel matrix from a tail must have full rank."""
    a = [list(c[i:i + r]) for i in range(start, start + r)]
    for j in range(r):
        pivot = next(i for i in range(j, r) if a[i][j])
        a[pivot], a[j] = a[j], a[pivot]
        for i in range(j + 1, r):
            a[i] = [a[j][j] * x - a[i][j] * y for x, y in zip(a[i], a[j])]


def run(k):
    words = [(0,)]
    for _ in range(N):
        words.append(iterate(k, words[-1]))
    tables = [factors(w) for w in words]
    seen = tables[-1].keys()
    cases = Counter()

    def counts(b):
        return tuple(t[b] for t in tables)

    def test(b):
        return b in tables[max(b) + k - 1]

    for size in range(1, 5):
        for word in product(range(7), repeat=size):
            q = min(word) // k
            u = translate(word, -q * k)
            assert test(word) == (word in seen)
            assert test(translate(u, k if q else 0)) == (word in seen)
            cases["membership"] += 1

    classes = {translate(b, -(min(b) // k) * k) for b in seen}
    for u in sorted(classes):
        m = max(u)
        if m + 2 * k - 1 > N:
            continue
        levels = [counts(translate(u, j * k)) for j in range(1 + N // k)]
        first = mul_d(levels[0], k)
        second = minus(mul_d(levels[1], k), delay(levels[0], k))
        assert min(first + second) >= 0
        assert sum(first[m + k:]) == sum(second[m + 2 * k:]) == 0
        assert test(translate(u, k))
        assert test(u) or 0 in u

        r = m + k
        left, right = words[r], translate(words[r - 1], k)
        b = translate(u, k)
        cross = sum(left[-i:] + right[:len(u) - i] == b for i in range(1, len(u)))
        assert cross == second[r + k - 1]
        for j, c in enumerate(levels):
            if j >= 2:
                assert mul_d(c, k) == delay(levels[j - 1], k)
            if not any(c):
                continue
            s = j + int(test(u))
            assert s >= 1
            p = c
            for _ in range(s):
                p = mul_d(p, k)
            degree_bound = m + j * k + (2 * k - 2 if j and test(u) else k - 1)
            assert not any(p[degree_bound + 1:])
            if j and degree_bound <= N:
                assert p[degree_bound] == (-cross if test(u) else cross)
            if degree_bound + 2 * s * (k - 1) <= N + 1:
                hankel(c, degree_bound + 1, s * (k - 1))
                cases["Hankel"] += 1
            cases["words"] += 1
        prev = Z
        for t in range(5):
            moment = tuple(sum(comb(j, t) * c[n] for j, c in enumerate(levels))
                           for n in range(N + 1))
            seed = (plus(first, second), second)[t] if t < 2 else Z
            assert mul_d(moment, k + 1) == plus(seed, delay(prev, k))
            prev = moment
            cases["moments"] += 1
        cases["classes"] += 1

    for t in range(1, (N + 1) // k):
        x = k * t
        assert counts((x, x)).index(1) == x + k - 1
        assert counts((x,)).index(1) == x
    return cases


if __name__ == "__main__":
    total = Counter()
    for alphabet in range(2, 6):
        total.update(run(alphabet))
    for kind, count in sorted(total.items()):
        print(f"{kind} {count}")
