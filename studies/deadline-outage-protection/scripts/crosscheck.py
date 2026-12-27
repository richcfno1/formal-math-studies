"""Small tests independent of the Hall and exchange proofs."""
from itertools import combinations, combinations_with_replacement as bags
from random import Random


def subsets(s, q):
    for i in range(min(len(s), q) + 1):
        yield from map(set, combinations(s, i))


def can_fit(W, E):
    if not W:
        return True
    return any(can_fit(W[1:], E | {t}) for t in W[0] - E)


def edf(W, E):
    left = set(range(len(W)))
    for t in sorted(set().union(*W) - E):
        ready = [j for j in left if t in W[j]]
        if ready:
            left.remove(min(ready, key=lambda j: (max(W[j]), j)))
    return not left


def robust(W, T, H, b):
    return all(can_fit(W, E) for E in subsets(T - H, b))


def interval_test(W, T, H, b):
    for i in T:
        for j in range(i, max(T)+1):
            I = set(range(i, j+1))
            d = sum(w <= I for w in W)
            if len(I) < d+b and len(I & H) < d:
                return False
    return True


def exhaustive(n):
    T = set(range(n))
    windows = [set(range(i, j+1)) for i in T for j in range(i, n)]
    systems = checks = 0
    for W in bags(windows, n-1):
        systems += 1
        for E in subsets(T, n):
            assert can_fit(W, E) == edf(W, E)
        for b in range(n+1):
            H = T.copy()
            for t in range(n):
                if interval_test(W, T, H-{t}, b):
                    H.remove(t)
            valid = []
            for Z in subsets(T, n):
                good = robust(W, T, Z, b)
                assert good == interval_test(W, T, Z, b)
                if good:
                    valid.append(Z)
                    assert all(len(H & set(range(t))) <= len(Z & set(range(t))) for t in range(n+1))
                checks += 1
            for Z in valid:
                if all(Z - {t} not in valid for t in Z):
                    assert len(Z) <= len(H)*(1 if b <= 2 else 2)
                for Y in valid:
                    if len(Z) == len(Y) and Z != Y:
                        # Test the first move of a shortest exchange path.
                        assert any((Z - {t}) | {u} in valid for t in Z-Y for u in Y-Z)
    print("Systems, protection tests", systems, checks)


def scattered():
    rng = Random(251)
    T = set(range(6))
    all_sets = list(subsets(T, len(T)))
    tested = 0
    for _ in range(200):
        W = [rng.choice(all_sets[1:]) for _ in range(rng.randrange(1, 7))]
        if not can_fit(W, set()):
            continue
        bad = [E for E in all_sets if len(E) <= 2 and not can_fit(W, E)]
        for b in (1, 2):
            valid = [H for H in all_sets if all(len(E) > b or H & E for E in bad)]
            m = min(map(len, valid))
            for H in valid:
                if all(H - {t} not in valid for t in H):
                    assert len(H) == m
            tested += 1
    print("Scattered eligibility tests", tested)
    # Dropping time convexity can invalidate EDF.
    W = [{0, 1}, {0, 2}]
    assert can_fit(W, {2}) and not edf(W, {2})


def chain(k):
    last = 2*k+1
    W = [set(range(6*i+(i != 0), 6*i+8+(i == last))) for i in range(last+1)]
    for b, first, pairs in [(7, 1, k), (8, 0, k+1)]:
        answer = {6*(first+2*r)+7 for r in range(pairs)}
        T = set().union(*W)
        assert interval_test(W, T, answer, b)
        if k <= 2:
            winners = [H for H in subsets(T, pairs) if interval_test(W, T, H, b)]
            assert winners == [answer]
    if k > 0:
        assert interval_test(W, T, {6*(1+2*r)+7 for r in range(k)} | {0, max(T)}, 8)
    print("Chain length", len(W))


if __name__ == "__main__":
    for n in range(2, 5):
        exhaustive(n)
    scattered()
    for b in range(3, 11):
        T = set(range(1, 2*b))
        W = [set(range(1, b+1)), set(range(b, 2*b))]
        assert interval_test(W, T, {b}, b)
        assert interval_test(W, T, {1, 2*b-1}, b)
        assert not interval_test(W, T, {1}, b)
        assert not interval_test(W, T, {2*b-1}, b)
    print("Tight examples, budgets 3 through 10")
    for k in (0, 1, 2, 4, 8):
        chain(k)
