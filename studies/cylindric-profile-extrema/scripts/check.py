"""Independent finite tests. Only Python's standard library is required."""

from itertools import combinations, product

LIMIT = 60


def spectrum(n, marks):
    """Visit target sites directly instead of reconstructing them from ranks."""
    marked = set(marks)
    return (0,) + tuple(
        sum((x + d) % n not in marked for x in marked) for d in range(1, n)
    ) + (1,)


def coefficients(m):
    """Insert one unrestricted color at a time in increasing size order."""
    result = [1] + [0] * LIMIT
    for part in range(1, LIMIT + 1):
        for _ in range(m[(part - 1) % (len(m) - 1) + 1]):
            for degree in range(part, LIMIT + 1):
                result[degree] += result[degree - part]
    return result


def potential(m):
    return [sum(max(0, t - d) * a for d, a in enumerate(m)) for t in range(len(m))]


def balanced(n, marks):
    k = len(marks)
    for r in range(1, k):
        distances = [(marks[(i + r) % k] - x) % n for i, x in enumerate(marks)]
        if max(distances) - min(distances) > 1:
            return False
    return True


def check(n, k):
    lo = spectrum(n, range(k))
    hi = spectrum(n, (i * n // k for i in range(k)))
    support_count = 0
    spectra = set()
    for others in combinations(range(1, n), k - 1):
        marks = (0,) + others
        support_count += 1
        m = spectrum(n, marks)
        assert (m == hi) == balanced(n, marks)
        assert (m == lo) == (m[1] == 1)
        spectra.add(m)

    all_counts = {m: coefficients(m) for m in spectra}
    potentials = {m: potential(m) for m in spectra}
    assert len({tuple(v[: n // 2]) for v in all_counts.values()}) == len(spectra)
    for m, counts in all_counts.items():
        for j, value in enumerate(counts):
            assert all_counts[lo][j] <= value <= all_counts[hi][j]
            if j >= 3:
                assert (all_counts[lo][j] == value) == (m == lo)
            if j >= n // 2 - 1 and (n != 2 * j or min(k, n - k) != 2):
                assert (all_counts[hi][j] == value) == (m == hi)
    if k == 2 and n >= 4:
        near = spectrum(n, (0, n // 2 - 1))
        assert near != hi
        assert all(
            (x == y) == (j + 1 < n // 2 or 2 * j == n)
            for j, (x, y) in enumerate(zip(all_counts[near], all_counts[hi]))
        )

    comparisons = 0
    for a, b in product(spectra, repeat=2):
        diff = [x - y for x, y in zip(potentials[a], potentials[b])]
        assert diff == diff[::-1]
        if a == b or min(diff) < 0:
            continue
        comparisons += 1
        first = next(t for t, x in enumerate(diff) if x)
        diff.extend([0] * (LIMIT + 2 - len(diff)))
        for j, (x, y) in enumerate(zip(all_counts[a], all_counts[b])):
            tied = first >= j and diff[j + 1] == 0 and (diff[j] == 0 or a[1] == 2)
            assert x >= y and (x == y) == tied, (n, k, a, b, j, x, y)
    return support_count, len(spectra), comparisons


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are active.")
    assert spectrum(7, (0, 2, 5)) == (0, 3, 1, 2, 2, 1, 3, 1)
    totals = [check(n, k) for n in range(2, 15) for k in range(1, n)]
    print("supports, spectra, comparable pairs:", *(sum(c) for c in zip(*totals)))
    a = spectrum(10, (0, 5, 7, 8))
    b = spectrum(10, (0, 4, 5, 9))
    x, y = coefficients(a), coefficients(b)
    assert x[1] > y[1] and x[11] < y[11]
    print("crossing example, degrees 1 and 11:", (x[1], y[1]), (x[11], y[11]))
