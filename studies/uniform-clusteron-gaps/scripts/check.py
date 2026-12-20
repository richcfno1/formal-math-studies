"""Independent checks in the original room coordinates. Standard library only."""
from collections import defaultdict
from fractions import Fraction
from heapq import heappop, heappush
from math import comb, factorial


def initial(n):
    return tuple(range(n))


def legal(x, leftmost_run):
    """Enforce real vacancies by scanning one room at a time."""
    rooms = set(x)
    moves = []
    for a in x:
        if a+1 not in rooms:
            continue
        lo, hi = a-1, a+2
        while lo in rooms:
            lo -= 1
        while hi in rooms:
            hi += 1
        if moves and leftmost_run and lo != first:
            break
        first = lo
        y = tuple(sorted((rooms - {a, a+1}) | {lo, hi}))
        assert len(y) == len(x) and y < x
        moves.append(y)
    return moves


def evaluate(n, leftmost_run=False):
    # A move strictly decreases the sorted tuple lexicographically.
    # In decreasing order all incoming mass precedes a state's expansion.
    start = initial(n)
    masses = {start: Fraction(1)}
    queue = [tuple(-a for a in start)]
    terminal = {}
    seen = 0
    while queue:
        x = tuple(-a for a in heappop(queue))
        w = masses.pop(x)
        seen += 1
        next_states = legal(x, leftmost_run)
        if next_states:
            inc = w / len(next_states)
            for y in next_states:
                if y not in masses:
                    heappush(queue, tuple(-a for a in y))
                    masses[y] = inc
                else:
                    masses[y] += inc
        else:
            gaps = [b-a-1 for a, b in zip(x, x[1:])]
            assert sorted(gaps) == [1]*(n-2)+[2]
            label = (-x[0], gaps.index(2)+1)
            assert label not in terminal
            terminal[label] = w
    assert sum(terminal.values()) == 1
    return terminal, seen


def formula(n, d, r):
    num = sum((-1)**j*comb(n-1,j)*(d-j)**(r-1)*(d-1-j)**(n-1-r) for j in range(d))
    return Fraction(num, factorial(n-1))


def check(n):
    actual, visited = evaluate(n)
    alt, other = evaluate(n, True)
    assert alt == actual
    marg = defaultdict(Fraction)
    for d in range(1, n):
        for r in range(1, n):
            p = formula(n, d, r)
            assert actual.get((d,r), 0) == p
            marg[r] += p
    assert set(marg.values()) == {Fraction(1, n-1)}
    print(f"{n:2d} {visited:9d} {other:9d} {len(actual):5d} {str(marg[1]):>6}")
    if n == 5:
        print("N=5, rows d, columns r, entries times 4!")
        for d in range(1, n):
            print(*(str(actual.get((d,r),0)*24) for r in range(1,n)))


if __name__ == "__main__":
    print(" N  all moves first run  ends  Pr(r)")
    for n in range(2,15):
        check(n)
    print("Original room dynamics, joint formula, normalization and marginal law PASS")
    print("Equal joint laws for all-pairs and leftmost-run uniform selection PASS")
