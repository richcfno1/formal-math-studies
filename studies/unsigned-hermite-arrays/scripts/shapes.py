"""Enumerate unordered positive station sizes and test every surviving split."""


def partitions(n, low=1):
    if n == 0:
        yield ()
        return
    for t in range(low, n+1):
        for tail in partitions(n-t, t):
            yield (t,)+tail


def good(d, r, parts):
    # Keeping the smallest entries gives the hardest surviving multiset.
    kept = parts[:max(0, len(parts)-r)]
    sums = 1
    for v in kept:
        sums |= sums << v
    return not any((sums >> k) & 1 for k in range(max(sum(kept)-d+1, 0), d))


def check(d, r):
    target = 2*d + r - 1
    solutions = {w for w in partitions(target) if good(d, r, w)}
    assert not any(good(d, r, w) for w in partitions(target-1))
    expected = {(1,)*target} if r > 1 else {
        (t,)*(2*d//t) for t in range(1, d+1) if d % t == 0}
    assert solutions == expected, (d, r, solutions)
    return len(solutions)


if __name__ == "__main__":
    print("Optimal multisets", sum(check(d, r) for d in range(1, 13) for r in range(1, 5)))
