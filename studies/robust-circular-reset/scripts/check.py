"""Independent finite checks of the word, window and signature conventions.

Run with python -B scripts/check.py inside the study. Only standard Python is
used. No output or computation from this script enters the Lean development.
"""
from collections import defaultdict
from itertools import product
from math import comb


def template(n):
    return ("b" + "a" * (n - 1) + "b"
            + ("ab" + "a" * (n - 2) + "b") * (n - 3)
            + "ab" + "a" * (n - 1) + "b")


def literal(n, word):
    """Run the physical machine for each start and deleted index, including none."""
    for start in range(n):
        for omitted in range(-1, len(word)):
            x = start
            for index, c in enumerate(word):
                if index != omitted:
                    x = (x + 1) % n if c == "a" else (0 if x == n - 1 else x)
            if x != 0:
                return False
    return True


def slots(word):
    return [word[k + 1:].count("a") for k, c in enumerate(word) if c == "b"]


def pattern(n, word):
    d = n - 1
    times = set(slots(word))
    required = {i * d for i in range(d)} | {i * d + 1 for i in range(1, d + 1)}
    return required <= times and all(t % n != 1 for t in times)


def expected(n, k):
    return sum(comb(n * n - 3 * n + 3 + k, e) for e in range(k + 1))


def literal_checks():
    for length in range(12):
        passed = []
        for letters in product("ab", repeat=length):
            word = "".join(letters)
            success = literal(3, word)
            assert success == pattern(3, word)
            if success:
                passed.append(word)
        if length == 9:
            assert passed == [template(3)]
        assert len(passed) == (0 if length < 9 else expected(3, length - 9))
    for n in range(3, 13):
        w = template(n)
        assert literal(n, w)
        for v in ("b" + "a" * (n - 1) + w, "b" + "a" * n + w[1:]):
            assert len(v) == n * n + n and literal(n, v) and not pattern(n, v)
    print("Literal checks passed for all 4095 words of length 0..11 at n=3")
    print("Both sharpness witnesses passed at n=3..12")


def machine(n):
    full = (1 << n) - 1
    top = 1 << (n - 1)
    rot = [((s << 1) & full) | (s >> (n - 1)) for s in range(full + 1)]
    merge = [(s & (top - 1)) | int(bool(s & top)) for s in range(full + 1)]
    return full, rot, merge


def length_checks(n):
    # U is the intact image. V includes zero or one omission, so V contains U.
    full, rot, merge = machine(n)
    states = {(full, full): 1}
    counts = []
    for length in range(n * n + n):
        count = states.get((1, 1), 0)
        if length < n * n:
            assert count == 0
        else:
            assert count == expected(n, length - n * n)
            counts.append(count)
        nxt = defaultdict(int)
        for (u, v), multiplicity in states.items():
            for f in (rot, merge):
                nxt[f[u], f[v] | u] += multiplicity
        states = nxt
    print(f"n={n}  counts at lengths n^2 to n^2+n-1  {counts}")


def signature_checks(n):
    # Enumerate every reduced gap vector, including a trailing rotation gap.
    # A leading rotation block does not change the full initial image.
    full, rot, merge = machine(n)
    d = n - 1
    found = set()
    for gaps in product(range(n), repeat=2 * d):
        u = v = full
        for gap in gaps:
            u, v = merge[u], merge[v] | u
            for _ in range(gap):
                u, v = rot[u], rot[v] | u
        if v == 1:
            found.add(tuple(-sum(gaps[i:]) % n for i in range(len(gaps))))
    assert len(found) == comb(2 * d - 2, d - 1) - comb(2 * d - 2, d)
    print(f"n={n}  distinct successful signatures  {len(found)}")


if __name__ == "__main__":
    literal_checks()
    for size in range(3, 10):
        length_checks(size)
    for size in range(3, 6):
        signature_checks(size)
