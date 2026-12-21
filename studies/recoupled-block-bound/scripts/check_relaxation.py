"""Finite checks for the proof guide appendix. All tests use integers or exact rationals."""

from fractions import Fraction
from math import isqrt


def auxiliary_law(numerator, levels):
    """Enumerate every rounding interval and cyclic shift at the given eta."""
    N = 16 * ((1 << levels) - 1)
    # theta is uniform on [0,1). Store boundaries on the scale [0,N).
    targets = [16 * numerator * ((1 << (levels - t)) - 1)
               for t in range(levels + 1)]
    cuts = sorted({0, N} | {(-z) % N for z in targets})
    marginal = [0] * (16 * levels)
    rounding_mean = [0] * (levels + 1)
    total = 0
    for lo, hi in zip(cuts, cuts[1:]):
        rounded = [(z + lo) // N for z in targets]
        assert rounded == [(z + hi - 1) // N for z in targets]
        assert rounded[0] == numerator and rounded[-1] == 0
        counts = [x - 2 * y for x, y in zip(rounded, rounded[1:])]
        assert all(0 <= c <= 16 for c in counts)
        assert all(abs(c * N - 16 * numerator) < 3 * N for c in counts)
        for t, z in enumerate(rounded):
            rounding_mean[t] += (hi - lo) * z
        for start in range(16):
            weight = 0
            total += hi - lo
            for t, c in enumerate(counts):
                for pos in range(c):
                    col = 16 * t + (start + pos) % 16
                    marginal[col] += hi - lo
                    weight += 1 << t
            assert weight == numerator
    assert rounding_mean == targets
    assert total == 16 * N
    assert all(v == 16 * numerator for v in marginal)
    return 16 * (len(cuts) - 1)


def noise_check(m):
    """Check the affine endpoint r=1 in (A4), using t as small as possible.

    For integer counts s,t,u the bracket in (A4) is
       B = h(u/m) - h(s/m) + alpha*(2*u - 2*s - t)/m.
    Raise 2 to 4*m times each side of B <= -delta + (2+3*alpha)/m.
    This yields a comparison of integers and covers endpoints with 0**0=1.
    The other endpoint is symmetric. We need not impose u <= s+t.
    """
    t = m // 2 - 1
    e = [s ** (4 * s) * (m - s) ** (4 * (m - s)) for s in range(m + 1)]
    right_factor = (1 << (4 * m + 8)) * 3 ** (6 + 2 * t)
    left_factors = [3 ** (4 * j + 3 * m) for j in range(m + 1)]
    pairs = 0
    for u in range(t, m + 1):
        bound = e[u] * right_factor
        for s in range(t, u + 1):
            assert e[s] * left_factors[u - s] <= bound
            pairs += 1
    return pairs


def check(p):
    assert p >= 19 and p % 4 == 3
    assert all(p % d for d in range(2, isqrt(p) + 1))
    m = 2 * p
    residues = {i * i % p for i in range(1, p)}
    out = [{(i + a) % p for a in residues} for i in range(p)]
    for i in range(p):
        assert i not in out[i] and len(out[i]) == (p - 1) // 2
        for j in range(i):
            assert (i in out[j]) != (j in out[i])
            assert len(out[i] & out[j]) == (p - 3) // 4
    # Integer v=2*i+b stands for the point (i,b).
    H = [{a} | {2*j + b for j in out[a // 2] for b in (0, 1)}
         for a in range(m)]
    D = {2*i for i in range(1, p)}

    def overlap(a, subset):
        # The numerator of u_a(subset), over m-1.
        return len(H[a] & subset) + (p - 1) * (a in subset)

    for a in range(m):
        assert len(H[a]) == p and overlap(a, H[a]) == m - 1
        assert sum(a in s for s in H) == p
        assert sum(overlap(b, {a}) for b in range(m)) == m - 1
        for b in range(a):
            assert overlap(a, H[b]) + overlap(b, H[a]) == m - 2

    r = [Fraction(m - 2 - overlap(a, D), m - 1) for a in range(m)]
    half = Fraction(1, 2)
    gap = half - sum(r) / m
    assert gap == Fraction(1, m * (m - 1)) and gap > 0
    assert min(r) >= Fraction(1, 5) and max(r) <= Fraction(4, 5)
    levels = 1
    while 16 * ((1 << levels) - 1) < m ** 3:
        levels += 1
    N = 16 * ((1 << levels) - 1)
    eta_num = [-((-value * N) // 1) for value in r]
    for a, value in enumerate(eta_num):
        assert r[a] <= Fraction(value, N) < r[a] + Fraction(1, N)
        assert Fraction(value, N) + Fraction(overlap(a, D), m - 1) >= Fraction(m - 2, m - 1)
    # The conditional law only depends on eta. Test each distinct law once.
    samples = sum(auxiliary_law(value, levels) for value in sorted(set(eta_num)))
    eta_mean = Fraction(sum(eta_num), m * N)
    assert half - eta_mean >= Fraction(1, 2 * m ** 2)

    # The integer vector mq equals m times the correction vector q.
    col0 = [int(0 in out[i]) - int(i in out[0]) for i in range(p)]
    mq = [col0[i] + ((2*b - 1) * p if i else 0)
          for i in range(p) for b in range(2)]
    assert sum(mq) == 0 and max(map(abs, mq)) < m
    # Denominator of all template masses is m^7. X has mass m/m^7.
    masses = [m ** 6 - 1 + x for x in mq]
    total = m ** 7
    assert min(masses) > 0 and sum(masses) + m == total
    for v in range(m):
        assert sum(mq[a] for a in range(m) if v in H[a]) == p - 1 - m * (v in D)
        hits = sum(masses[a] for a in range(m) if v in H[a]) + m * (v in D)
        assert hits == total // 2 - 1
    aux_hits = sum(x * y for x, y in zip(masses, eta_num)) + m * N
    aux_gap = half - Fraction(aux_hits, total * N)
    assert aux_gap >= Fraction(1, total)
    assert half - Fraction(m // 2 - 1, m) == Fraction(1, m)
    pairs = noise_check(m)
    print(f"p={p:3}  mean gap={gap}  rounded laws={len(set(eta_num))}  "
          f"weighted outcomes={samples:4}  noise pairs={pairs:5}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the checks are active.")
    for prime in (19, 23, 31, 43, 59, 79, 103, 127):
        check(prime)
    print("All finite checks passed. No enumeration of the full union closure or row multiplicities.")
