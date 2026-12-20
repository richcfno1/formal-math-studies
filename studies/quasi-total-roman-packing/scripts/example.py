"""Direct verification on labeled simple graphs up to six vertices."""
from itertools import combinations
from collections import Counter


def families(n):
    m = 1 << n
    masks = range(m)
    pairs = [(1 << u, 1 << v) for u, v in combinations(range(n), 2)]
    for code in range(1 << len(pairs)):
        edges = [0] * m
        for i, (a, b) in enumerate(pairs):
            if code & (1 << i):
                edges[a] |= b
                edges[b] |= a
        if all(edges[1 << i] for i in range(n)):
            yield edges


def check(n):
    m = 1 << n
    full = m - 1
    subsets = range(1, m)
    cost = [x.bit_count() for x in range(m)]
    states = sorted((cost[s] + cost[d], s, d)
                    for s in subsets for d in range(m) if d & ~s == 0)
    count = Counter()
    for adj in families(n):
        closed = [0] * m
        packed = [True] * m
        printed = [True] * m
        rank = [0] * m
        g = t = n
        rho = q = 0
        for s in subsets:
            i = s & -s
            r = s ^ i
            adj[s] = adj[i] | adj[r]
            closed[s] = adj[s] | s
            if adj[s] == full:
                t = min(t, cost[s])
            if closed[s] == full:
                g = min(g, cost[s])
            packed[s] = packed[r] and not closed[i] & closed[r]
            if packed[s]:
                rank[s] = cost[s]
                rho = max(rho, cost[s])
            else:
                rank[s] = max(rank[s ^ (1 << j)] for j in range(n) if s >> j & 1)
            printed[s] = printed[r] and all(
                closed[i] & closed[1 << j] for j in range(n) if r >> j & 1)
            if printed[s]:
                q = max(q, cost[s])
        opt = n
        for w, s, d in states:
            if s | adj[d] == full and d & ~adj[s] == 0:
                orphan = (s ^ d) & ~adj[d]
                assert g + t <= w + rank[orphan]
                opt = min(opt, w)
                count["functions"] += 1
        assert g + t <= opt + rho
        count["graphs"] += 1
        count["equal"] += int(g + t == opt + rho)
        count["literalfails"] += int(g + t > opt + q)
    print(n, dict(count), flush=True)
    return count


if __name__ == "__main__":
    s = sum((check(n) for n in range(2, 7)), Counter())
    print("All graphs", dict(s))
