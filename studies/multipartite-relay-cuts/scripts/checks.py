"""Rational tests using augmenting paths and direct physical link loads."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import defaultdict, deque
from random import Random

rng = Random(2187)


def allocate(sites, cap, dem):
    """Independent max-flow test on resources and group loads."""
    residual = defaultdict(dict)

    def edge(u, v, c):
        residual[u][v] = c
        residual[v][u] = F(0)

    for i in sites:
        edge(i, "t", dem[i])
    for ij, c in cap.items():
        edge("s", ij, c)
        for i in ij:
            edge(ij, i, c)
    while True:
        parent = {"s": None}
        q = deque(["s"])
        while q and "t" not in parent:
            u = q.popleft()
            for v, c in residual[u].items():
                if c > 0 and v not in parent:
                    q.append(v)
                    parent[v] = u
        if "t" not in parent:
            break
        path, v = [], "t"
        while v != "s":
            path.append((parent[v], v))
            v = parent[v]
        qty = min(residual[u][v] for u, v in path)
        for u, v in path:
            residual[u][v] -= qty
            residual[v][u] += qty
    if any(residual[i]["t"] for i in sites):
        return None
    return {(i, j): residual[i][tuple(sorted((i, j)))] for i, j in product(sites, repeat=2)
            if i != j}


def check_physical(ports, group, weight, demand, mass, rates, cap, x):
    flow = defaultdict(F)
    for (u, v), qty in demand.items():
        i = group[u]
        delivered = F(0)
        for z in ports:
            j = group[z]
            if i != j:
                part = qty*x[i, j]*weight[z]/(mass[i]*rates[i]*mass[j])
                delivered += part
                flow[u, z] += part
                flow[z, v] += part
        assert delivered == qty
    for u, v in combinations(ports, 2):
        i, j = group[u], group[v]
        value = flow[u, v]+flow[v, u]
        if i == j:
            assert value == 0
        else:
            factor = weight[u]*weight[v]/(mass[i]*mass[j])
            assert value == (x[i, j]+x[j, i])*factor
            assert value <= cap[tuple(sorted((i, j)))]*factor


def longer_paths(group, weight, demand, rates, mass, need, base, cuts):
    """Use arbitrary external detours and infer sufficient pair quotas."""
    walk_rng = Random(len(group)+31*len(demand))
    link = defaultdict(F)
    for (a, b), qty in demand.items():
        candidates = [g for g in rates if g != group[a]]
        walk_rng.shuffle(candidates)
        path = [a]
        for g in candidates[:3]:
            path.append(walk_rng.choice([v for v in group if group[v] == g]))
        path.append(b)
        for u, v in zip(path, path[1:]):
            link[tuple(sorted((u, v)))] += qty
    bound = defaultdict(F)
    for (u, v), traffic in link.items():
        ij = tuple(sorted((group[u], group[v])))
        bound[ij] = max(bound[ij], traffic/(weight[u]*weight[v]))
    cap = {ij: bound[ij]*m for ij, m in base.items()}
    assert all(sum(need[i] for i in s) <= sum(c for ij, c in cap.items()
               if s.intersection(ij)) for s in cuts)
    x = allocate(rates, cap, need)
    assert x is not None
    check_physical(group, group, weight, demand, mass, rates, cap, x)


def family():
    """Enumerate single-set obstructions with two ports per group."""
    tests = 0
    for n in range(3, 9):
        sites = range(n)
        for k in range(1, n-1):
            u = set(range(k))
            prices = {}
            for l in range(1, n+1):
                for s in combinations(sites, l):
                    prices[s] = F(2*len(u.intersection(s)), l*(2*n-l-1))
            peak = prices.pop(tuple(range(k)))
            assert peak == F(2, 2*n-k-1) > max(prices.values())
            tests += 1
    return tests


def test():
    calls = physical = interior = 0
    for trial in range(160):
        # Nonuniform weights come from incident traffic within each failed group.
        sites = range(2+trial % 6)
        group, weight, demand, mass, rates = {}, {}, {}, {}, {}
        for i in sites:
            nodes = [(i, j) for j in range(2+rng.randrange(4))]
            rates[i] = F(rng.randrange(6))
            for u in nodes:
                group[u] = i
                weight[u] = F(0)
            for u, v in combinations(nodes, 2):
                q = F(rng.randint(1, 4))
                weight[u] += q
                weight[v] += q
                if rates[i]:
                    demand[(v, u) if rng.randrange(2) else (u, v)] = q*rates[i]
            mass[i] = sum(weight[u] for u in nodes)

        need = {i: mass[i]*rates[i] for i in sites}
        base = {(i, j): mass[i]*mass[j] for i, j in combinations(sites, 2)}
        cuts = [set(t) for k in range(1, len(sites)+1) for t in combinations(sites, k)]
        prefix = [{i for i in sites if rates[i] >= rates[j]} for j in sites]

        longer_paths(group, weight, demand, rates, mass, need, base, cuts)

        def ratio(s):
            return sum(need[i] for i in s)/sum(c for ij, c in base.items() if s.intersection(ij))

        best = max(map(ratio, cuts))
        assert best == max(map(ratio, prefix))
        interior += best > max([ratio(set(sites))]+[ratio({i}) for i in sites])
        for t in (0, best, best*F(999, 1000), best*F(1001, 1000), None):
            cap = {ij: c*(rng.randrange(4)*F(1, 10) if t is None else t)
                   for ij, c in base.items()}
            allocation = allocate(sites, cap, need)
            calls += 1
            passed = all(sum(need[i] for i in s) <= sum(c for ij, c in cap.items()
                         if s.intersection(ij)) for s in cuts)
            assert passed == (allocation is not None)
            if t is not None:
                assert passed == (best <= t)
            if passed:
                check_physical(group, group, weight, demand, mass, rates, cap, allocation)
                physical += 1
    assert interior > 0
    print(f"Passed 160 detour tests and {family()} unique bottleneck tests.")
    print(f"Passed {calls} max-flow comparisons, {physical} routed instances,"
          f" {interior} strict interior bottlenecks.")


if __name__ == "__main__":
    test()
