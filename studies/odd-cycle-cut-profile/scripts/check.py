"""Independent exact checks of the profile. Lean uses no data from this script."""

from fractions import Fraction as Q
from itertools import combinations, product


def complete_profiles(limit):
    """Check every ordered positive integer five-part composition up to limit."""
    checked = qualified = low_equal = cap_equal = high_equal = 0
    for n in range(5, limit + 1):
        for a, b, c, e in combinations(range(1, n), 4):
            checked += 1
            m = (a, b-a, c-b, e-c, n-e)
            d = min(m[i-2] + m[i] for i in range(5))
            if 8*d <= 3*n:
                continue
            qualified += 1
            r = min(m[i-1] * m[i] for i in range(5))
            assert (3*d-n)**2 <= r and 25*r <= n*n
            assert 6*r <= d*(n-d)
            bottom = (3*d-n,)*2 + (n-2*d,)*3
            crown = (2*n-2*d, 3*d, 2*n-2*d, 2*n-2*d, 3*d)
            rotations = [m[i:] + m[:i] for i in range(5)]
            assert (r == (3*d-n)**2) == (bottom in rotations)
            assert (6*r == d*(n-d)) == any(
                tuple(6*x for x in v) == crown for v in rotations
            )
            assert (25*r == n*n) == (len(set(m)) == 1)
            low_equal += r == (3*d-n)**2
            cap_equal += 6*r == d*(n-d)
            high_equal += 25*r == n*n
    print(f"Compositions: {checked}, above threshold: {qualified}")
    print(f"Equalities: lower {low_equal}, binary cap {cap_equal}, upper {high_equal}")


def test_kernel(w, labels, scale, d, r):
    """Measure degrees and minimize monochromatic mass over all cuts."""
    assert min(w) > 0 and sum(w) == 1
    degree = [Q(0)] * len(w)
    joins = [Q(0)] * 5
    edges = []
    for i, j in combinations(range(len(w)), 2):
        if (labels[i] - labels[j]) % 5 not in (1, 4):
            continue
        a = scale(i, j)
        assert 0 <= a <= 1
        degree[i] += a*w[j]
        degree[j] += a*w[i]
        mass = a*w[i]*w[j]
        edges.append((i, j, mass))
        k = labels[i] if (labels[i]+1) % 5 == labels[j] else labels[j]
        joins[k] += mass
    assert min(degree) == d
    cuts = product((0, 1), repeat=len(w))
    assert min(sum(v for i, j, v in edges if b[i] == b[j]) for b in cuts) == r
    return min(joins)


def bisect(test):
    lo, hi = Q(0), Q(1, 5)
    for _ in range(40):
        q = (lo + hi)/2
        if test(q):
            lo = q
        else:
            hi = q
    return lo


def split_optima():
    """Compare the best whole-class cut to the actual optimum."""
    w = (Q(1, 10),) * 2 + (Q(1, 5),) * 4
    for k in range(1, 25):
        p = 1 - Q(k, 200)
        seam = test_kernel(w, (0, 0, 1, 2, 3, 4),
                           lambda i, j: p if (i, j) in ((0, 2), (1, 5)) else 1,
                           (1+p)/5, p/25)
        assert seam == (1+p)/50 and seam > p/25
    print("Strict improvement by splitting: 24 examples, 1536 colorings")


def constructions():
    five = six = seven = 0
    labels = tuple(range(5))
    for k in range(376, 400):
        d = Q(k, 1000)
        low, high, span = 3*d-1, 1-2*d, 1-5*d/2
        cap = d*(1-d)/6
        for t in range(5):
            u = t*span/4
            w = (low+4*u/3, low+u, high-2*u/3, high-2*u/3, high-u)
            test_kernel(w, labels, lambda i, j: 1, d, w[0]*w[1])
            five += 1

        def fits(q):
            return 2*q*q + 4*d*q <= d

        q1 = bisect(lambda q: q*q <= cap)
        q2 = bisect(fits)
        middle, top = (q1+q2)/2, (q2+Q(1, 5))/2
        assert middle**2 > cap and fits(middle) and not fits(top)
        test_kernel((1-4*middle,) + (middle,)*4, labels,
                    lambda i, j: d/(2*middle) if i == 0 else 1, d, middle**2)
        five += 1

        for q in ((low+q1)/2, middle, top):
            z = (1-2*q)/3
            e = min(z-q, q+z-d)
            test_kernel((q, q, z, z-e, z, e), labels + (3,),
                        lambda i, j: d/(2*z) if j == 5 else 1, d, q*q)
            six += 1
            test_kernel((q, q, d-z, z-e, z, 2*z-d, e), labels + (2, 3),
                        lambda i, j: int((i, j) != (5, 6)), d, q*q)
            seven += 1
    print(f"Exact cut checks: {five} five-atom, {six} six-atom, {seven} seven-atom")
    print(f"Colorings: {32*five + 64*six + 128*seven}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so that assertions execute.")
    complete_profiles(40)
    constructions()
    split_optima()
