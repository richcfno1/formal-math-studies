"""Check the push/pop rule from forbidden pairs directly. Standard library only."""
from itertools import permutations, combinations
from math import factorial


def admissible(stack):
    # The stack is read top first. Each pair realizes 12 or 21.
    up = down = False
    for a, b in combinations(stack, 2):
        assert a != b
        if a < b:
            up = True
        else:
            down = True
        if up and down:
            return False
    return True


def step(p):
    out, stack = [], []
    for x in p:
        while not admissible([x] + stack):
            out.append(stack.pop(0))
        stack.insert(0, x)
    return tuple(out + stack)


def bound(n):
    return 2*n - (3 if n % 2 else 4)


def records(p):
    return {x for i, x in enumerate(p) if x == max(p[i:]) or x == min(p[i:])}


def family(n):
    if n % 2:
        return tuple(range(2, n)) + (1, n)
    return (n,) + tuple(range(2, n)) + (1,)


def trajectory(p):
    dest = tuple(sorted(p))
    path = [p]
    while path[-1] != dest:
        assert len(path) <= bound(len(p))
        path.append(step(path[-1]))
    return path


def check(n):
    dest = tuple(range(1, n + 1))
    back = dest[::-1]
    dist = {dest: 0}
    rec_bound = upper = worst = 0
    for p in permutations(dest):
        stack, q = [], p
        while q not in dist:
            assert len(stack) <= bound(n)
            stack.append(q)
            q = step(q)
        while stack:
            y = stack.pop()
            dist[y] = dist[q]+1
            q = y
        a = dist[p]
        if upper < a:
            upper, worst = a, 1
        elif upper == a:
            worst += 1
        u = p
        for k in range(a+1):
            if u in (dest, back):
                break
            u = step(u)
        assert u in (dest, back)
        r = records(p)
        assert r <= records(step(p))
        assert k + 2 <= 2*n-len(r)
        if k + 2 == 2*n-len(r):
            rec_bound += 1
            if n % 2 == 0:
                assert len(r) == 3 and {p[0],p[-1]} == {1,n}
            else:
                assert len(r) <= 4
                if p[-1] in (1,n):
                    assert len(r) == 2
    assert upper == bound(n) == dist[family(n)]
    assert len(dist) == factorial(n)
    print(f"{n:2d} {factorial(n):8d} {upper:5d} {worst:7d} {rec_bound:9d}")


if __name__ == "__main__":
    print(" n   tested  mmax optimal  equality")
    for n in range(3, 10):
        check(n)
    for n in range(3, 36):
        path = trajectory(family(n))
        assert len(path) == bound(n)+1
        assert path[-2] == path[-1][::-1]
        if n in (5, 6):
            print(f"n={n}", " -> ".join("".join(map(str, p)) for p in path))
    print("All permutations through n=9 PASS")
    print("Two explicit extremal families through n=35 PASS")
