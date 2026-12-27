"""Rational checks on the folded tent map. No numerical data enter Lean."""

from fractions import Fraction as Q


def T(x):
    return min(2*x, 2-2*x)


def loss(p, x):
    return 2*(1 if 2*p > 1 else -1)*(p-x) + T(p)-T(x)


def potential(p, x):
    return min(abs(x-p), p, 1-p)


def switch(p, j):
    if j == 0:
        return 1-p
    u = switch(T(p), j-1)
    return (1-u/2) if 2*p > 1 else u/2


def tests():
    grid = [Q(i, 80) for i in range(81)]
    for p in grid:
        for x in grid:
            u, d = loss(p, x), abs(x-p)
            assert max(0, 2*d-abs(T(x)-T(p))) <= u <= 4*d
            if d <= Q(1, 4):
                assert u <= 4*potential(p, x)-2*potential(T(p), T(x))
    for p in (Q(1, 3), Q(1, 2), Q(123, 631), Q(11, 64)):
        for j in range(24):
            q, x = p, switch(p, j)
            a = abs(x-p)
            for i in range(j):
                assert loss(q, x) == 0
                q, x = T(q), T(x)
            assert abs(1-2*q) == a * 2**j
            assert loss(q, x) == 2*abs(1-2*q) and T(q) == T(x)


if __name__ == "__main__":
    tests()
    print("All exact tests passed.")
    # Distance 2^(-n-k)/4 and loss 2^(-k-1) r^n for a switch at time n.
    for r in [Q(1, 3), Q(1, 2), Q(3, 4)]:
        print("r", r, "loss / shell weight", [float(Q(1, 2)/(2*r)**k)
                                              for k in [1, 4, 8, 16]])
