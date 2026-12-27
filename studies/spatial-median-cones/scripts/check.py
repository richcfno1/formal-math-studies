"""Numerical attempts to violate the finite-dimensional criteria."""

from cmath import exp
from itertools import product
from math import asin, cos, hypot, pi, sin, sqrt
from random import Random


def polygon(s, t):
    """Return unit complex directions with weighted sum t."""
    if not s:
        assert abs(t) < 1e-8
        return []
    u = s[-1]
    r = min(sum(s[:-1]), t+u)
    z = polygon(s[:-1], r)
    if r < 1e-10 or u < 1e-10:
        return z + [1]
    if t < 1e-10:
        return z + [-1]
    a = (r*r+t*t-u*u)/(2*t)
    b = sqrt(max(0., r*r-a*a))
    v = complex(a, b)/r
    return [x*v for x in z] + [complex(t-a, -b)/u]


def test(w, rho, rng):
    c = [sqrt(1-x*x) for x in rho]
    s = [u*x for u, x in zip(w, rho)]
    axial = sum(u*x for u, x in zip(w, c))
    residual = max(0, 2*max(s)-sum(s))
    discrepancy = min(abs(sum(x*v for x, v in zip(s, t)))
                      for t in product((-1, 1), repeat=len(w)))
    assert discrepancy+1e-9 >= residual
    z = polygon(s, residual)
    assert abs(sum(x*v for x, v in zip(s, z))-residual) < 1e-6
    for v, a, r in zip(z, c, rho):
        assert abs(abs(v)-1) < 1e-6
        # Radius of tangent contact measured directly from the origin.
        assert abs(hypot(1-a*a, a*r*abs(v))-r) < 1e-6
    for dim in (2, 3):
        optimum = hypot(axial, discrepancy if dim == 2 else residual)
        for _ in range(50):
            x, y = 0., 0j
            for u, r in zip(w, rho):
                a = asin(r)*rng.uniform(-1., 1.)
                t = exp(2j*pi*rng.random()) if dim == 3 else 1.
                x += u*cos(a)
                y += u*t*sin(a)
            assert hypot(x, abs(y))+1e-9 >= optimum


if __name__ == "__main__":
    rng = Random(26613)
    count = 0
    for n in range(1, 11):
        for _ in range(40):
            test([rng.randint(0, 8) for _ in range(n)],
                 [rng.choice([0., .99999, rng.random()]) for _ in range(n)], rng)
            count += 1
        test([1]*n, [.6]*n, rng)
        count += 1
    print("Passed", count, "profiles, including", 100*count, "interior tests.")
