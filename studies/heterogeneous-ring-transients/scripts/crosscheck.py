"""Finite off-trust tests. Evolve gaps directly and compare to static formulas."""
from itertools import product


def test(s, v):
    n, c = len(s), min(v)
    delta = sum(s) - n * c
    span = 2 * (n - 1)
    eps = min((x - c for x in v if x > c), default=1)
    limit = max(span, n - 2 + (delta + eps - 1) // eps)

    def drift(i, k):
        return sum(s[(i + j) % n] - c for j in range(k))

    def slow(i, d):
        return any(v[(i + j) % n] == c for j in range(d + 1))

    if delta <= 0:
        values = [[drift(i - k, k) for k in range(n)] for i in range(n)]
        u = list(map(max, values))
        phase = [s[i] + u[i] - u[(i + 1) % n] for i in range(n)]
        age = [row.index(x) for row, x in zip(values, u)]
        assert age == [next(k for k in range(n) if u[i - k] == 0) for i in range(n)]
        clocks = [a + next(b for b in range(n) if v[(i - a - b) % n] == c)
                  if a else 0 for i, a in enumerate(age)]
        assert max(clocks) <= span
    if delta >= 0:
        m = [min(drift(i, d) for d in range(span + 1) if slow(i, d))
             for i in range(n)]
        fixed = [s[i] - m[i] + m[(i + 1) % n] for i in range(n)]
        assert all(min(x, y) == c for x, y in zip(v, fixed))

    state, cum = list(s), [0] * n
    for t in range(limit + 3):
        flow = list(map(min, v, state))
        if delta <= 0:
            assert (max(state) <= c) == (t >= max(clocks))
            assert (state == [phase[(i + t) % n] for i in range(n)]) == (t >= max(clocks))
            for i in range(n):
                y = (i + t) % n
                assert (cum[i] == drift(i, t) - u[y]) == (t >= clocks[y])
        if delta >= 0:
            assert (state == fixed) == (cum == m) == (min(flow) == max(flow) == c)
            if t >= span:
                ready = all((t - d) * (v[(i + j) % n] - c) >= m[i] - drift(i, d)
                            for i in range(n) for d in range(n - 1) for j in range(d + 1))
                assert (cum == m) == ready
            if t >= limit:
                assert state == fixed
        state = [x - flow[i] + flow[(i + 1) % n] for i, x in enumerate(state)]
        cum = [y + f - c for y, f in zip(cum, flow)]


def inverse(s):
    """Use simulated stationary profiles to compare every pair of nonempty slow masks."""
    n = len(s)
    rows = {}
    for v in product([1, 2], repeat=n):
        if 1 not in v:
            continue
        state, m = list(s), [0] * n
        for _ in range(3 * n + sum(s)):
            flow = list(map(min, v, state))
            if all(f == 1 for f in flow):
                break
            m = [y + f - 1 for y, f in zip(m, flow)]
            state = [x - flow[i] + flow[(i + 1) % n] for i, x in enumerate(state)]
        else:
            raise AssertionError("Late stationary transition")
        rows[v] = tuple(state), m
    base = rows[(1,) * n][1]
    for v, (state, m) in rows.items():
        charged = [i for i in range(n) if state[i] - 1 + m[i] - base[i] > 0]
        for w, (other, _) in rows.items():
            assert (state == other) == all(v[i] == w[i] for i in charged)
    assert (len(set(row[0] for row in rows.values())) == len(rows)) == (min(s) > 1)
    return len(rows) ** 2


if __name__ == "__main__":
    counts = [0, 0, 0]
    for n in range(1, 5):
        for s in product(range(4), repeat=n):
            for v in product(range(1, 4), repeat=n):
                test(s, v)
                delta = sum(s) - n * min(v)
                counts[1 + (delta > 0) - (delta < 0)] += 1
    print("Negative, zero, positive drift:", *counts)
    for n in range(2, 16):
        test([n] + [0] * (n - 1), [2, 1] + [2] * (n - 2))
        test([1] * (n - 2) + [32, 1], [3] * (n - 1) + [1])
    print("Passed 28 further sharp-family cases.")
    pairs = sum(inverse(s) for n in range(2, 6) for s in product(range(4), repeat=n)
                if sum(s) >= n)
    print("Ordered mask pairs:", pairs)
