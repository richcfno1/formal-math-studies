"""Independent PBW expansion and exhaustive small-word tests in prime characteristic."""

from collections import defaultdict
from itertools import product


def normal(form, letter, p, wall):
    out = defaultdict(int)
    for (i, j), a in form.items():
        if letter == "U":
            out[i + 1, j] += a
        else:
            out[i, j + 1] += a
            if i:
                out[i - 1, j] += i * a
    return {k: a % p for k, a in out.items()
            if a % p and k[1] < p and (not wall or k[0] < wall)}


def scan(word, p, wall):
    out = {}
    for i in range(p):
        j, a = i, 1
        for letter in word:
            if letter == "D":
                a = a * j % p
                j -= 1
            else:
                j += 1
                if wall and j == wall:
                    a = 0
            if not a:
                break
        if a:
            out[i] = (j, a)
    return out


def check(p, wall, length):
    # Action order, so the next letter multiplies the operator on the left.
    forms, scans, shortest = {}, {}, {}
    count = 0
    for n in range(length + 1):
        for word in product('UD', repeat=n):
            form = {(0, 0): 1}
            for letter in word:
                form = normal(form, letter, p, wall)
            profile = scan(word, p, wall)
            key, value = tuple(sorted(form.items())), tuple(profile.items())
            assert forms.setdefault(key, value) == value
            assert scans.setdefault(value, key) == key
            count += 1
            if profile and wall == p:
                i, end = min(profile), max(profile)
                j = profile[i][0]
                width = end - i
                assert list(profile) == list(range(i, end + 1))
                assert all(v[0] - u == j - i for u, v in profile.items())
                bound = 2 * (p - 1 - width) - abs(j - i)
                assert n >= bound and (n - bound) % 2 == 0
                assert shortest.setdefault((i, end, j), n) == bound
    for i in range(p):
        example = "U" * (p - 1 - i) + "D" * (p - 1)
        assert list(scan(example, p, wall)) == [i]
    return count, len(forms), len(shortest)



def pattern(p, shift, silent):
    word = "DU" if 0 in silent else ""
    for i in range(p - 1, 0, -1):
        word += "U"
        if i in silent:
            word += "DU"
    return word + "U" * (shift - p + 1)


def masks(p):
    cases = witnesses = 0
    for wall in (0, p, 2 * p, 3 * p):
        for shift in range(p - 1, p + 3):
            window = {i for i in range(p) if not wall or i + shift < wall}
            for bits in product((0, 1), repeat=len(window)):
                silent = {i for i, bit in zip(sorted(window), bits) if bit}
                w = pattern(p, shift, silent)
                assert len(w) == shift + 2 * len(silent)
                assert set(scan(w, p, wall)) == window - silent
                cases += 1
                if silent == window:
                    continue
                i = min(window - silent)
                loop = "DU" if i else "UD"
                v = pattern(p, shift, silent | {i})
                for k in range(len(silent) + 1, p + 2):
                    a = loop * (k - len(silent)) + w
                    b = loop * (k - len(silent) - 1) + v
                    assert a.count("D") == b.count("D") == k
                    f, g = scan(a, p, wall), scan(b, p, wall)
                    assert not (silent & (f.keys() | g.keys()))
                    assert i in f and i not in g
                    witnesses += 1
    return cases, witnesses


if __name__ == "__main__":
    for prime in (2, 3, 5, 7):
        print("masks and witnesses", prime, masks(prime))
        for limit in (0, prime, 2 * prime):
            print(prime, limit, check(prime, limit, 9))
