"""Independent distance check for the base drawing, with no third-party packages.
Small m only. The strong-orientation upper bound is proved symbolically in Lean.
"""
from collections import deque


def orientation(m):
    n = 2*m
    D = [set() for _ in range(n+1)]
    D[n].update(range(n))
    D[0].add(1)
    for j in range(1, m):
        a, b = 2*j, 2*j+1
        D[a].add(a-2)
        D[b-2].update([a,b])
        D[b].add(a)
    for u in range(n+1):
        for v in range(n+1):
            adjacent = u != v and (n in (u,v) or abs(u-v) <= 2)
            assert int(u in D[v]) + int(v in D[u]) == int(adjacent)
    return D


def distances(D, source):
    queue = deque([source])
    values = {source: 0}
    while queue:
        u = queue.popleft()
        for v in D[u]:
            if v not in values:
                values[v] = values[u]+1
                queue.append(v)
    return values


def check(m):
    n = 2*m
    D = orientation(m)
    rows = [distances(D,u) for u in range(n+1)]
    assert all(set(row)==set(range(n)) for row in rows[:-1])
    assert set(rows[-1]) == set(range(n+1))
    for i in range(m):
        for j in range(i+1,m):
            pairs = [(2*i,2*j),(2*j+1,2*i+1),(2*i,2*j+1),(2*j,2*i+1)]
            for x,y in pairs:
                assert rows[x][y] >= i+j and rows[y][x] >= j-i
    total = sum(sum(row.values()) for row in rows)
    assert 3*total >= n**3-3*n**2+2*n
    return total


if __name__ == "__main__":
    for m in (2,3,4,5,6,10,25,50):
        print(f"m={m}, vertices={2*m+1}, W(E)={check(m)}")
