"""Independent finite checks for weighted Hanoi paths and tie spectra.

Run with Python 3.10+ and no third-party packages. Disc tuples start with
the largest disc. Histogram counts are ordered pairs with prescribed
largest pegs 0 and 1. These tests are outside the Lean proof.
"""

from collections import Counter
from functools import lru_cache
from heapq import heappop, heappush
from itertools import product

PEGS = range(3)


@lru_cache(maxsize=None)
def moves(state):
    """Generate the actual graph from exposed discs on the three pegs."""
    exposed = [-1, -1, -1]
    for disc, peg in enumerate(state):
        exposed[peg] = disc  # The greatest index is the smallest disc.
    result = []
    for p, disc in enumerate(exposed):
        if disc < 0:
            continue
        for q in PEGS:
            if p != q and exposed[q] < disc:
                result.append((disc, state[:disc] + (q,) + state[disc + 1:]))
    return result


def shortest(weights, start):
    """Bit k of counts[v] records an optimum with k largest-disc moves."""
    distance, counts = {start: 0}, {start: 1}
    queue = [(0, start)]
    while queue:
        dist, state = heappop(queue)
        if dist != distance[state]:
            continue
        for disc, nxt in moves(state):
            alt = dist + weights[disc]
            ways = counts[state] << (disc == 0)
            if nxt not in distance or alt < distance[nxt]:
                distance[nxt], counts[nxt] = alt, ways
                heappush(queue, (alt, nxt))
            elif alt == distance[nxt]:
                # Positive weights put every predecessor before nxt.
                counts[nxt] |= ways
    return distance, counts


def digits(weights):
    """Return the increasing transfer digits, smallest disc first."""
    result, cap = [], 0
    for w in reversed(weights):
        result.append(w + cap)
        cap += result[-1]
    return result


def corners(weights):
    fees = digits(weights)[::-1]
    result = {}
    for state in product(PEGS, repeat=len(weights)):
        cost = []
        for goal in PEGS:
            value = 0
            for peg, fee in zip(state, fees):
                if peg != goal:
                    value += fee
                    goal = 3 - peg - goal
            cost.append(value)
        result[state] = cost
    return result


def check_paths():
    sources = endpoints = ties = 0
    for n in range(1, 5):
        for weights in product(range(1, 4), repeat=n):
            top, lower = weights[0], weights[1:]
            c, cap = corners(lower), sum(digits(lower))
            for x, a in c.items():
                distance, counts = shortest(weights, (0,) + x)
                sources += 1
                assert len(distance) == 3**n
                for y, b in c.items():
                    target = (1,) + y
                    direct = a[2] + top + b[2]
                    via = a[1] + 2 * top + cap + b[0]
                    optimum = min(direct, via)
                    expected = 2 * (direct == optimum) + 4 * (via == optimum)
                    assert distance[target] == optimum, (weights, x, y)
                    assert counts[target] == expected, (weights, x, y)
                    assert counts[(0,) + y] == 1
                    endpoints += 1
                    ties += direct == via
    return sources, endpoints, ties


def histogram(weights):
    """Compute all probe thresholds via a direct pair-difference count."""
    c = list(corners(weights).values())
    cap = sum(digits(weights))
    left = Counter(a[2] - a[1] for a in c)
    right = Counter(a[2] - a[0] for a in c)
    result = Counter()
    for u, m in left.items():
        for v, n in right.items():
            result[u + v - cap] += m * n
    assert sum(result.values()) == 9**len(weights)
    return result


def polynomial(weights):
    """Multiply each three-term factor twice using sparse coefficients."""
    coeff = Counter({0: 1})
    for a in digits(weights):
        for _ in range(2):
            new = Counter()
            for i, v in coeff.items():
                for j in (0, a, 2 * a):
                    new[i + j] += v
            coeff = new
    return coeff


def invert(observations):
    """Use only nonzero high-half readings. No disc count is supplied."""
    if not observations:
        return ()
    cap = max(observations)
    # d = cap - probe ranges up to the largest integer strictly below cap/2.
    cutoff = (cap - 1) // 2
    residual = [observations.get(cap - d, 0) for d in range(cutoff + 1)]
    assert residual[0] == 1
    fees = []
    while True:
        a = next((d for d in range(1, cutoff + 1) if residual[d]), None)
        if a is None:
            break
        assert residual[a] == 2
        fees.append(a)
        # Triangular division by (1 + X^a + X^(2a))^2 modulo X^(cutoff+1).
        for d in range(a, cutoff + 1):
            for j, factor in enumerate((2, 3, 2, 1), 1):
                if d >= j * a:
                    residual[d] -= factor * residual[d - j * a]
            assert residual[d] >= 0
    fees.append(cap - sum(fees))  # The unique digit strictly above cap/2.
    weights, prefix = [], 0
    for a in fees:
        assert a > prefix
        weights.append(a - prefix)
        prefix += a
    return tuple(reversed(weights))


def invert_mod3(cap, sample):
    """Greedy scan using only residues and the capacity."""
    fees = []
    for d in range(1, (cap+1)//2):
        prediction = Counter({0: 1})
        for a in fees:
            updated = Counter()
            for i, count in prediction.items():
                for j, mult in enumerate((1, 2, 3, 2, 1)):
                    if i + j*a <= d:
                        updated[i + j*a] += mult * count
            prediction = updated
        gap = (sample[cap-d] - prediction[d]) % 3
        assert gap in (0, 2)
        if gap:
            fees.append(d)
    if cap:
        fees.append(cap - sum(fees))
    return tuple(reversed([a - sum(fees[:i]) for i, a in enumerate(fees)]))


def check_spectra():
    tests = pairs = observations = 0
    for n in range(5):
        for weights in product(range(1, 5), repeat=n):
            cap = sum(digits(weights))
            table, coeff = histogram(weights), polynomial(weights)
            assert table == Counter({cap - d: v for d, v in coeff.items()})
            assert table[cap] == 1 and table[cap + 1] == 0
            high = {p: table[p] for p in range(cap // 2 + 1, cap + 2) if table[p]}
            assert invert(high) == weights
            assert invert_mod3(cap, Counter({p: n % 3 for p, n in high.items()})) == weights
            tests += 1
            pairs += 9**n
            observations += cap - cap // 2
    return tests, pairs, observations


def check_cutoffs():
    # Each pair has the same cap and the same number of lower discs.
    # Moving one unit of cost to the smaller disc delays the first
    # differing high-half coefficient until the specified probe.
    for t in range(1, 41):
        for w in (3, 4):
            cap = w + 2 * t
            x, y = histogram((w, t)), histogram((w - 2, t + 1))
            assert x[cap - t] == 2 and y[cap - t] == 0
            assert all(x[p] == y[p] for p in range(cap - t + 1, cap + 2))
    return 80


@lru_cache(maxsize=None)
def towers(cap):
    """All price lists with this full transfer cost, with no length bound."""
    if cap == 0:
        return [()]
    return [(cap - 2*s, *tail) for s in range((cap-1)//2 + 1) for tail in towers(s)]


def check_thresholds():
    lists = scenarios = 0
    for cap in range(1, 41):
        readings = {}
        for weights in towers(cap):
            assert sum(digits(weights)) == cap
            vals = histogram(weights)
            readings[weights] = tuple(vals[cap-i] for i in range(cap))
            assert invert_mod3(cap, {p: vals[p] % 3 for p in range(1, cap+1)}) == weights
        lists += len(readings)
        for width in range(1, cap+1):
            for modulus in (None, 3):
                for fixed in (False, True):
                    signatures = {
                        (len(w) if fixed else None,
                         tuple(x % modulus if modulus else x for x in sig[:width]))
                        for w, sig in readings.items()
                    }
                    injective = len(signatures) == len(readings)
                    assert injective == (cap <= 2*width + 2*fixed)
                    scenarios += 1
    return lists, scenarios


def main():
    sources, endpoints, ties = check_paths()
    print(f"Dijkstra sources {sources}, ordered endpoint pairs {endpoints}, ties {ties}")
    tests, pairs, observations = check_spectra()
    print(f"Spectra and inversions {tests}, lower-state pairs {pairs}, high probes {observations}")
    print(f"Truncation collisions {check_cutoffs()}")
    lists, scenarios = check_thresholds()
    print(f"Full capacity classes to 40, lists {lists}, cutoff scenarios {scenarios}")


if __name__ == "__main__":
    main()
