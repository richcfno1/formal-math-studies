"""Exact checks in Python 3.10+, standard library only.

An independent simplex tableau uses all binary ranks and all possible
surviving compositions. No two-rank recurrence is used in the oracle.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement


def simplex(constraints):
    """Maximize the final original variable from the all-slack basis."""
    width = len(constraints[0][0])
    height = len(constraints)
    basic = [width+i for i in range(height)]
    rows = [list(map(Q, a)) + [Q(i == j) for j in range(height)] + [Q(rhs)]
            for i, (a, rhs) in enumerate(constraints)]
    objective = [Q(0)]*(width+height+1)
    objective[width-1] = Q(-1)
    rows.append(objective)
    while True:
        # Bland's rule resolves ties at the degenerate origin.
        j = next((i for i, x in enumerate(rows[-1][:-1]) if x < 0), None)
        if j is None:
            return rows[-1][-1]
        _, _, leaving = min((r[-1]/r[j], basic[i], i)
                            for i, r in enumerate(rows[:-1]) if r[j] > 0)
        pivot = rows[leaving]
        pivot = [a/pivot[j] for a in pivot]
        rows[leaving] = pivot
        basic[leaving] = j
        for i, r in enumerate(rows):
            if i != leaving and r[j]:
                rows[i] = [x-r[j]*y for x, y in zip(r, pivot)]


def oracle(n, m, s):
    # One variable for each number of high opponents, plus the guarantee.
    constraints = []
    for k in range(n+1):
        row = [0]*(n+1)
        if k:
            row[k-1] = k
        if k < n:
            row[k] = n-k
        constraints.append((row, int(k > m)))
        if k <= m:
            continue
        for h in range(max(0, s-n+k), min(s, k)+1):
            row = [0]*(n+1)
            row[-1] = 1
            if k:
                row[k-1] = -h
            if k < n:
                row[k] = -(s-h)
            constraints.append((row, 0))
    return simplex(constraints)


def design(n, m, s):
    indices = range(m+1, s, 2)
    rows = [(1, 0, 0)]
    for k in reversed(indices):
        rows = [(k*(k+1)*a, (s-k)*(n-k-1)*x, (s-k)*(a+(n-k-1)*y))
                for a, x, y in rows]
        rows += [(1, 1, 0), ((n-s)*k, 0, s-k)]
    t = min([Q(1, n)] + [Q(y, a-x+n*y) for a, x, y in rows if a-x+n*y > 0])
    b = 1-n*t
    r = [Q(0)]*(m+2) + [t]*(n-m)
    z = t
    for k in indices:
        e = k*z/(s-k)
        assert (n-s)*e <= b
        r[k+1] = t+e
        if n == k+1:
            assert (k+1)*e <= b
            z = Q(0)
        else:
            z = max(Q(0), ((k+1)*e-b)/(n-k-1))
            r[k+2] = t-z
    assert z == 0
    return s*t, r


def check(n, m, s):
    value, r = design(n, m, s)
    ref = oracle(n, m, s)
    assert value == ref, (n, m, s, value, ref)
    k = m+1
    assert (value > 0) == (k < s)
    if s:
        assert value < Q(s, n)
    if k < s:
        assert value <= Q(s-k, n-k)
        if n-s >= k+1:
            assert value == Q(s-k, n-k)
        if s <= k+2:
            assert value == Q(s*(s-k), n*(s-k)+k*max(n-s, k+1))
    assert min(r) >= 0
    for j in range(n+1):
        payments = [r[j]]*j + [r[j+1]]*(n-j)
        assert sum(payments) <= int(j > m)
        assert sum(sorted(payments)[:s]) >= value*int(j > m)
    return value, r


def main():
    count = profiles = 0
    for n in range(2, 10):
        for m in range(1, n):
            for s in range(n+1):
                value, r = check(n, m, s)
                count += 1
                if n > 6:
                    continue
                for u in combinations_with_replacement(range(4), n):
                    bids = u[::-1]
                    payments = []
                    for i in range(n):
                        others = bids[:i]+bids[i+1:]
                        payments.append(sum(y*(r[j+2]-r[j+1])
                                            for j, y in enumerate(others)))
                    assert min(payments) >= 0
                    assert sum(payments) <= bids[m]
                    assert sum(sorted(payments)[:s]) >= value*bids[m]
                    profiles += 1
    for n, m, s in [(12, 6, 12), (13, 2, 9), (15, 5, 11), (16, 1, 15)]:
        check(n, m, s)
        count += 1
    print(count, "exact simplex comparisons and", profiles, "rank profiles passed")
    for s in range(7):
        print("n=6, m=1, s =", s, "optimum =", design(6, 1, s)[0])


if __name__ == "__main__":
    main()
