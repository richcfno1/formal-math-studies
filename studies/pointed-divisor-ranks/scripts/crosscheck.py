"""Finite checks by reduced Laplacians. This script is outside the Lean proof.

Use one representative of each connected simple graph on at most four
vertices. For each multiplicity compute the actual minima and counts before
comparing with the rectangle predictions. For the inverse problem compare
twisted ranks, class partitions and all choices of one omitted vertex.
"""

from functools import lru_cache
from itertools import combinations
from math import comb


def compositions(d, n):
    """All effective divisors of degree d on n labelled vertices."""
    if n == 1:
        yield (d,)
    else:
        for i in range(d + 1):
            for rest in compositions(d - i, n - 1):
                yield (i,) + rest


def minor(matrix, i, j):
    return [row[:j] + row[j + 1:] for k, row in enumerate(matrix) if k != i]


def determinant(matrix):
    if not matrix:
        return 1
    return sum((-1)**j * a * determinant(minor(matrix, 0, j))
               for j, a in enumerate(matrix[0]) if a)


def exact_search(n, edges, m):
    """Construct rank and minimum queries from effective divisor classes."""
    lap = [[0] * n for _ in range(n)]
    for u, v in edges:
        lap[u][u] += m
        lap[v][v] += m
        lap[u][v] -= m
        lap[v][u] -= m

    # Delete the last vertex. At fixed degree the difference is determined
    # by its first n-1 coordinates x. It is principal exactly when L^-1 x
    # is integral, equivalently when adj(L) x vanishes modulo det(L).
    reduced = minor(lap, n - 1, n - 1)
    mod = determinant(reduced)
    if mod <= 0:
        raise ValueError("Expected a connected graph")
    indices = range(n - 1)
    adj = [[(-1)**(i + j) * determinant(minor(reduced, j, i))
            for j in indices] for i in indices]

    def key(divisor):
        return tuple(sum(row[j] * divisor[j] for j in indices) % mod
                     for row in adj)

    @lru_cache(maxsize=None)
    def effective(d):
        return {key(x) for x in compositions(d, n)}

    def passes(x, d, r):
        residual = effective(d - r)
        return all(tuple((x[i] - a[i]) % mod for i in indices) in residual
                   for a in effective(r))

    @lru_cache(maxsize=None)
    def rank(x, d):
        for r in range(d + 1):
            if not passes(x, d, r):
                return r - 1
        return d

    def minimum(r):
        # Smaller attacks extend to degree r by adding chips. Any class
        # passing all attacks has an effective representative. Degree n*r
        # suffices by putting r chips at each vertex.
        for d in range(r, n * r + 1):
            count = sum(passes(x, d, r) for x in effective(d))
            if count:
                return d, count
        raise AssertionError("The constant divisor should suffice")

    return minimum, rank, key, mod


def degree_zero(n, key, mod):
    """Generate the class group from [i] - [last] using Laplacian keys."""
    zero = (0,) * n
    pending = [zero]
    seen = {key(zero)}
    for divisor in pending:
        for i in range(n - 1):
            x = list(divisor)
            x[i] += 1
            x[-1] -= 1
            c = key(x)
            if c not in seen:
                seen.add(c)
                pending.append(tuple(x))
    if len(seen) != mod:
        raise AssertionError(("class group", len(seen), mod))
    return pending


def rank_value(divisor, m):
    quota = 1 + sum(x // m for x in divisor)
    prices = [x % m + 1 for x in divisor]
    return max(quota * t - sum(max(0, t - c) for c in prices)
               for t in range(m + 1)) - 1


def check_profiles(n, m, rank, key, mod):
    """Compare the three equivalence relations on classes at each mark."""
    divisors = degree_zero(n, key, mod)
    g = (n - 1) * (m - 1)
    # Degrees outside this window have class-independent ranks. Within it
    # use the first failed attack size, including for negative coefficients.
    shifts = range(2 * g - 1)
    samples = []
    for w in range(n):
        full, sparse, marked = [], [], []
        for divisor in divisors:
            profile = []
            for z in shifts:
                x = list(divisor)
                x[w] += z
                observed = rank(key(x), z)
                if observed != rank_value(x, m):
                    raise AssertionError(("rank", n, m, divisor, w, z, observed))
                profile.append(observed)
            full.append(tuple(profile))
            sparse.append(tuple(profile[z] for z in shifts if z % m in (0, 1)))
            prices = [x % m + 1 for x in divisor]
            marked.append((tuple(sorted(prices)), prices[w]))
        for i, j in combinations(range(mod), 2):
            if not ((sparse[i] == sparse[j]) == (full[i] == full[j])
                    == (marked[i] == marked[j])):
                raise AssertionError(("profiles", n, m, w, divisors[i], divisors[j]))
        samples.append(sparse)

    # Check all choices of n-1 marks. No minimality is assumed at degree 0.
    for omitted in range(n):
        signatures = {tuple(samples[w][i] for w in range(n) if w != omitted)
                      for i in range(mod)}
        if len(signatures) != mod:
            raise AssertionError(("resolution", n, m, omitted))
    return n * mod * len(shifts), n * comb(mod, 2)


def prediction(n, m, r):
    rectangles = [(p, t) for p in range(1, n + 1) for t in range(1, m + 1)
                  if p * t >= r + 1]
    gain = max(((n - p) * (m - t) for p, t in rectangles), default=0)
    degree = (n - 1) * (m - 1) + r - gain
    if gain == 0:
        return degree, m**(n - 1)
    deficits = [p * t - r - 1 for p, t in rectangles if (n - p) * (m - t) == gain]
    return degree, sum(comb(n + h - 1, h) for h in deficits)


def graphs():
    for n in range(1, 5):
        path = [(i, i + 1) for i in range(n - 1)]
        yield "path", n, path
        if n >= 3:
            yield "cycle", n, path + [(0, n - 1)]
    yield "star", 4, [(0, 1), (0, 2), (0, 3)]
    yield "triangle with leaf", 4, [(0, 1), (1, 2), (0, 2), (2, 3)]
    complete = list(combinations(range(4), 2))
    yield "diamond", 4, complete[:-1]
    yield "complete", 4, complete


def main():
    trees = below = at = above = zero = 0
    classes = ranks = pairs = mark_sets = 0
    for name, n, edges in graphs():
        for m in range(1, 10):
            minimum, rank, key, mod = exact_search(n, edges, m)
            if len(edges) == n - 1 and n >= 2 and 2 <= m <= 4:
                rank_checks, pair_checks = check_profiles(n, m, rank, key, mod)
                classes += mod
                ranks += rank_checks
                pairs += pair_checks
                mark_sets += n
            for r in range(5):
                d, count = minimum(r)
                bound, tree_count = prediction(n, m, r)
                context = (name, n, m, r, d, count, bound, tree_count)
                threshold = n * ((r + 1) // 2) + (r + 1) % 2
                if n >= 2 and r >= 1 and (bound == n * r) != (m >= threshold):
                    raise AssertionError(context)
                if len(edges) == n - 1:
                    trees += 1
                    if (d, count) != (bound, tree_count):
                        raise AssertionError(context)
                    if (n, m, r) == (4, 4, 4):
                        print(f"{name} n=m=r=4: degree {d}, {count} classes")
                elif r == 0:
                    zero += 1
                    if (d, count) != (0, 1):
                        raise AssertionError(context)
                else:
                    if m < threshold:
                        below += 1
                        if d <= bound:
                            raise AssertionError(context)
                    else:
                        at += m == threshold
                        above += m > threshold
                        if (d, count) != (bound, 1):
                            raise AssertionError(context)
    print(f"Trees: {trees}. Cyclic graphs: {zero} at rank zero, "
          f"{below} below, {at} at, {above} above the transition.")
    print(f"PASS: {trees + zero + below + at + above} graph, multiplicity and rank triples.")
    print(f"PASS: {classes} degree-zero classes, {ranks} twisted ranks, "
          f"{pairs} marked pairs, {mark_sets} resolving sets.")


if __name__ == "__main__":
    main()
