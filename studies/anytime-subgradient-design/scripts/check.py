"""Small rational trajectories and high-precision checks of the endpoint recurrence.
Outside the Lean trust base.
"""

from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from itertools import product


def upper(h, x):
    def phi(a, s):
        v = min(1, a/(2*s)) if s else 1
        return v*(a-s*v)
    return max([phi(x, sum(h))] + [phi(a, sum(h[i+1:])) for i, a in enumerate(h)])


def stress():
    trials = 0
    for h in product((Q(0), Q(1, 8), Q(1), Q(3)), repeat=4):
        cap = upper(h, Q(1))
        for radius in (Q(1, 7), Q(1, 2)):
            for lo, hi, x in product((Q(1, 9), Q(1, 2), Q(1)), repeat=3):
                for a in h:
                    g = max(-lo, min(hi, x/radius))
                    x = max(Q(-1), min(Q(1), x-a*g))
                g = max(-lo, min(hi, x/radius))
                assert g*x-radius*g*g/2 <= cap
                trials += 1
    return trials


def endpoint(n):
    b = [D(0)] * (n+1)
    b[n] = total = D(1)/n
    for i in range(n-1, 0, -1):
        b[i] = min(D(1)/i, 2*(total/n).sqrt())
        total += b[i]
        assert b[i+1] <= b[i] <= 2*b[i+1]
    start = 2*(total/n).sqrt()
    # Test all horizon caps using a separate maximization over every last crossing.
    for t in range(1, n+1):
        budget = D(t)*upper(b[1:t+1], start)
        assert budget <= 1 + D('1e-40')
    assert abs(budget - 1) < D('1e-40')
    return 1/start


def delayed():
    """Reverse a chosen core target, then check the full forward orbit."""
    trials = 0
    for h in product((Q(0), Q(1, 8), Q(1), Q(3)), repeat=4):
        for i, u in product(range(4), (Q(1), Q(1, 7), Q(3, 5))):
            eps = Q(1, 256)
            x = -eps
            for eta in reversed(h[:i]):
                if eta:
                    x *= -eps / (eta-eps)
                assert abs(x) <= eps
            for j, eta in enumerate(h):
                if j == i:
                    assert x == -eps
                x -= eta * max(-1, min(u, x/eps))
            g = max(-1, min(u, x/eps))
            assert g*x-eps*g*g/2 >= u*(h[i]-u*sum(h[i+1:])) - 2*eps
            trials += 1
    return trials


def mass_check(n):
    n = D(n)
    total = 1/n
    for i in reversed(range(1, int(n))):
        total += min(1/D(i), 2*(total/n).sqrt())
    h = n.ln()/2
    diff = total - (h + 1 + D(2).ln() + h.ln()/2)
    assert -3/(2*(h-3))-2*((h-3)/n).sqrt() <= diff
    assert diff <= (1+D(2).ln()+h.ln()/2)/(2*h-1)
    print(n, "mass", round(total, 9), "residual", round(diff, 9))



if __name__ == "__main__":
    getcontext().prec = 50
    print(stress(), "exact projected trajectories")
    print(delayed(), "exact delayed crossings")
    for n in [500, 1000, 10000, 100000]:
        mass_check(n)
    for n in list(range(1, 41)) + [80, 256]:
        c = endpoint(n)
        if n in [1, 2, 8, 32, 80, 256]:
            print(n, round(c, 9))
