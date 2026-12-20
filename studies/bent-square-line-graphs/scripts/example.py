"""Direct feasibility search for undirected line graphs of orientations."""
from itertools import combinations


def solve(vs, edges):
    # Assign a direction to each required meeting. Merge its endpoints.
    # Vertices have tail 2*x and head 2*x+1. Unforced endpoint identifications
    # are unnecessary, since further equalities cannot remedy a conflict.
    vs = list(vs)
    edges = list(edges)
    pairs = list(combinations(vs, 2))
    absent = set(pairs) - set(edges)

    def run(i, ids):
        if i == len(edges):
            return [(ids[2*x], ids[2*x+1]) for x in vs]
        x, y = edges[i]
        for a, b in [(x, y), (y, x)]:
            p, q = ids[2*a+1], ids[2*b]
            state = [q if z == p else z for z in ids]
            t, h = state[::2], state[1::2]
            if any(t[v] == h[v] for v in vs):
                continue
            if any(t[u] == h[v] or h[u] == t[v] for u,v in absent):
                continue
            if len({tuple(sorted((t[v], h[v]))) for v in vs}) < len(vs):
                continue
            found = run(i+1, state)
            if found is not None:
                return found
        return None

    return run(0, list(range(2*max(vs)+2)))


def graph():
    pairs = set()

    def add(x, y):
        pairs.add(tuple(sorted((x, y))))

    for x in [0, 4]:
        for y in [1, 5, 6]:
            add(x, y)
    for sq in [[3, 0, 1, 2], [3, 7, 8, 9], [7, 10, 11, 12]]:
        for x,y in zip(sq, sq[1:]+sq[:1]):
            add(x,y)
    for x in [11, 13]:
        for y in [14, 15, 16]:
            add(x,y)
    return sorted(pairs)


def test(vs):
    return solve(vs, [(x,y) for x,y in graph() if x in vs and y in vs])


def check(vs, arcs):
    assert len(vs) == len(arcs)
    assert all(x != y for x, y in arcs)
    assert len({tuple(sorted(a)) for a in arcs}) == len(arcs)
    expected = {(x,y) for x,y in graph() if x in vs and y in vs}
    found = {(x,y) for (x,(a,b)),(y,(c,d)) in combinations(zip(vs, arcs), 2)
             if a == d or b == c}
    assert found == expected


def main():
    vs = tuple(range(17))
    pending, visited, bad = {vs}, set(), set()
    while pending:
        nodes = pending.pop()
        visited.add(nodes)
        sol = test(nodes)
        if sol is not None:
            check(nodes, sol)
            # Every induced subgraph of this one is also representable.
            continue
        bad.add(nodes)
        children = {tuple(y for y in nodes if y != x) for x in nodes}
        pending |= children - visited
    minimal = [v for v in bad if not any(set(w) < set(v) for w in bad)]
    assert len(minimal) == 1
    core = minimal[0]
    assert core == (0,1,2,3,4,5,6,7,8,10,11,12)
    assert len(bad) == 2**(len(vs)-len(core))
    print(len(visited), "searched vertex sets,", len(bad), "not representable.")
    print("Unique minimal obstruction", core)
    print("Deletion certificates")
    for v in core:
        nodes = [i for i in vs if i != v]
        sol = test(nodes)
        check(nodes, sol)
        vals = list(dict.fromkeys(p for a in sol for p in a))
        print(v, " ".join("".join(chr(65 + vals.index(p)) for p in a) for a in sol))


if __name__ == "__main__":
    main()
