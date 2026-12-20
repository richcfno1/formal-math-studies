"""Independent integer tests. The finite proof in Records.lean does not call this."""
from math import factorial


def persistence(n, b, bijective=True):
    assert b >= (1 if bijective else 2)
    depth = 0
    while n >= b + bijective:
        p, old = 1, n
        while n:
            n, r = divmod(n - bijective, b)
            p *= r + bijective
        assert p < old
        n = p
        depth += 1
    return depth


def profile(n):
    hs = [persistence(n, b) for b in range(1, n + 1)]
    a = max(hs)
    return a, [b for b, h in enumerate(hs, start=1) if h == a]


def main():
    seen = {}
    for n in range(1, 673):
        a, bs = profile(n)
        seen.setdefault(a, []).append(n)
        assert a * (a + 1) <= n
        if n == a * (a + 1):
            assert bs == [a]
        q = a + 1
        assert n <= q * (factorial(q + 1) - 1)
    print("Level / members below next record (up to a=24)")
    for a in range(1, 25):
        m, end = a * (a + 1), (a + 1) * (a + 2)
        ns = [n for n in seen[a] if n < end]
        print(a, ns)
        assert ns[0] == m
        if a >= 6:
            assert ns == [m, (a + 1) ** 2, end - 1]
    for b in range(1, 51):
        for q in range(1, b + 1):
            for d in range(b):
                h = persistence((q + 1) * b - d, b)
                assert (h == q) == (factorial(q) * d < b)
    print("Two-digit factorial criterion through base 50 passed.")
    for q in range(1, 26):
        cutoff = (q + 1) * factorial(q + 1)
        for n in range(cutoff, cutoff + 100):
            b = n // (q + 1) + 1
            assert persistence(n, b) == persistence(n, b, False) == q
    print("Common-base construction through height 25 passed.")
    print("A(110), maximizing bases", profile(110))
    print("A(1471), maximizing bases", profile(1471))
    print("Height of 1471 at b=10", persistence(1471, 10))


if __name__ == "__main__":
    main()
