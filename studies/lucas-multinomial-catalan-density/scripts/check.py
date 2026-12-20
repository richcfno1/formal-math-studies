"""Exact finite checks of the signed quotient. No third-party dependencies."""
from fractions import Fraction
from math import prod


def examples(P, Q, ell, M):
    U = [0, 1]
    F = [1, 1]
    for _ in range(2, (ell + 1) * M + 1):
        U.append(P * U[-1] - Q * U[-2])
        F.append(F[-1] * U[-1])
    bad = []
    strong = []
    for n in range(1, M + 1):
        C = Fraction(F[(ell + 1) * n], F[n] ** (ell + 1) * U[n + 1] ** ell)
        if C.denominator != 1:
            bad.append((n, C.denominator))
        if (C / F[3]).denominator != 1:
            strong.append(n)
        if n <= 8:
            T = Fraction(prod(U[n+1 : (ell+1)*n+1]), F[n]**ell)
            assert C == T / U[n+1]**ell
    print(f"U({P},{Q}), ell={ell}, N={M}, 3!_U={F[3]}")
    print(f"{len(bad)} nonintegral cases (n, reduced denominator): {bad}")
    print(f"{len(strong)} failures of the stronger condition C in (3!_U) Z")
    return bad


if __name__ == "__main__":
    for P,Q,e in [(3,2,2), (2,-1,3), (1,-1,7), (1,2,9), (-3,2,2)]:
        exceptions = examples(P, Q, e, 60)
        if (P,Q,e) == (3,2,2):
            positive = exceptions
            assert all((2*3**j - 1, 3) in exceptions for j in range(4))
    assert positive == exceptions
