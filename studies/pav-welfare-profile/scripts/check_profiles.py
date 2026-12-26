"""Independent finite checks for the welfare profile. No input to Lean."""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement


def harmonic(i):
    return F(1, i + 1)


def cutoff(r, s):
    return s * (s + 1) if s < r else s * s + 3 * s + 1


def ratio(a, r, d, s):
    m = min(r, s)
    return (s + a(s) * (r + d - s)) / (d + m + a(s) * (r - m))


def profile(a, r, d):
    return min(ratio(a, r, d, s) for s in range(r + d + 1))


def local_checks():
    # Include a plateau, a drop to zero, and a nonconvex positive sequence.
    schedules = [
        harmonic, lambda i: F(1), lambda i: F(i == 0),
        lambda i: F(1 if i < 3 else 0),
        lambda i: F((10, 9, 2, 2, 1)[min(i, 4)], 10),
    ]
    tested = 0
    for k in range(1, 15):
        for a in schedules:
            previous = F(1)
            for d in range(1, k + 1):
                r = k - d
                q = profile(a, r, d)
                assert 0 < q <= previous
                previous = q
                for s in range(k + 1):
                    m = min(r, s)
                    equal = ratio(a, r, d, s) == q
                    if a is harmonic:
                        assert equal == ((not s or cutoff(r, s-1) <= k) and k <= cutoff(r, s))
                    for y in range(max(0, s-d), m+1):
                        x = s-y
                        for z in range(d+1):
                            loss = a(max(s-1, 0))
                            g1 = z*(d-x)*a(s) - (d-z)*x*loss
                            g2 = z*(r-y)*a(s) - (d-z)*y*loss
                            value = d*(s-q*(z+y)) + g1 + (1-q)*g2
                            assert value >= 0
                            if q < 1:
                                contact = (
                                    (z == d or not s or loss == 1)
                                    and (not z or equal)
                                    and (not z or a(s) == 1 or y == m)
                                )
                                assert (value == 0) == contact
                            tested += 1
    return tested


def witness_checks():
    tested = 0
    for k in range(1, 7):
        points = [sum(map(harmonic, range(s)), F(0)) for s in range(k+1)]
        for d in range(1, k+1):
            r = k-d
            W = set(range(k))
            J = set(range(k, k+d))
            U = J | set(range(r))
            for s in range(k+1):
                bloc = J | set(range(s))
                votes = [bloc]*(s+1) + [{i} for i in W - bloc]

                def evaluate(T):
                    counts = [len(T & ballot) for ballot in votes]
                    return sum(points[n] for n in counts), sum(counts)

                best = evaluate(W)[0]
                efficient = evaluate(U)[1]
                assert F(evaluate(W)[1], efficient) == ratio(harmonic, r, d, s)
                for T in combinations(range(k+d), k):
                    score, welfare = evaluate(set(T))
                    assert score <= best and welfare <= efficient
                    tested += 1
    return tested


def brute_two():
    # Two seats, four candidates, all anonymous electorates up to four voters.
    committees = [x for x in range(16) if x.bit_count() == 2]
    table = {T: [(0, 2, 3)[(T & B).bit_count()] for B in range(16)] for T in committees}
    tested = 0
    contacts = set()
    for n in range(1, 5):
        for votes in combinations_with_replacement(range(16), n):
            welfare = {T: sum((T & B).bit_count() for B in votes) for T in committees}
            score = {T: sum(table[T][B] for B in votes) for T in committees}
            tested += 1
            for W in committees:
                if any(score[T] > score[W] and (T & W).bit_count() == 1 for T in committees):
                    continue
                for U in committees:
                    if W == U or welfare[U] == 0:
                        continue
                    assert 4*welfare[W] >= 3*welfare[U]
                    if 4*welfare[W] == 3*welfare[U]:
                        active = sum(bool(W & B) for B in votes)
                        assert active == 3  # the gap puts the next count at least at 9/2
                        if n == 3 and score[W] == max(score.values()):
                            contacts.add((W & U).bit_count())
    assert contacts == {0, 1}
    return tested


if __name__ == "__main__":
    print(local_checks(), "ballot tests")
    print(witness_checks(), "committee comparisons")
    print(brute_two(), "anonymous electorates")
