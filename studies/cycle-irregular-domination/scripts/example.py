"""Independent checker and generator. Python 3.10+, standard library only.

python example.py                    # symbolic checks and 3 <= n <= 605
python example.py 51                 # print the centers in label order
"""
import itertools
from pathlib import Path
import re
import sys

BASE = Path(__file__).resolve().parent.parent / "lean"


def read():
    src = (BASE / "Remainders.lean").read_text("utf8")
    rows = {}
    for residue in range(6):
        block = src.split(f"def data{residue} : List Row :=", 1)[1].split("theorem", 1)[0]
        data = []
        for line in block.splitlines():
            if "⟨" in line:
                c, y, a, j, t, k, s = map(int, re.findall(r"-?\d+", line))
                data.append((c, y, a, j, t, k, s, "true" in line))
        rows[residue] = data
    small = (BASE / "Small.lean").read_text("utf8")
    samples = {int(n): list(map(int, ys.split(",")))
               for n, ys in re.findall(r"def small(\d+) := points \d+\s+\[([,\d]+)\]", small)}
    assert set(samples) == set(range(3, 24))
    return rows, samples


TABLE, SMALL = read()


def centers(n):
    if n < 3:
        raise ValueError("Require n >= 3")
    if n < 24:
        return SMALL[n][:]
    q, r = divmod(n - 24, 6)
    result = {}
    for c, y, a, j, t, k, s, _ in TABLE[r]:
        for i in range(t*q+k):
            label = a*q+j+2*i
            assert label not in result
            result[label] = c*q+y+s*i
    assert len(result) == 2*n+1
    return [result[j] for j in range(2*n+1)]


def check(n):
    ys = centers(n)
    N = 4*n
    assert len(ys) == len(set(ys)) == 2*n+1
    assert min(ys) >= 0 and max(ys) < N
    seen = set()
    for j, y in enumerate(ys):
        for x in {(y+j) % N, (y-j) % N}:
            assert x not in seen and min(abs(y-x), N-abs(y-x)) == j
            seen.add(x)
    assert len(seen) == N


def bounds(p):
    a, b, d, t, k = p
    u, v = (a, b), (a+t*d, b+d*(k-1))
    return (u, v) if d >= 0 else (v, u)


def category(x, y):
    lx, ux = bounds(x)
    ly, uy = bounds(y)
    if (ux[0] <= ly[0] and ux[1] < ly[1]) or (uy[0] <= lx[0] and uy[1] < lx[1]):
        return 0
    for k in (2, 3):
        if x[2] % k == y[2] % k == 0 and (x[0]-y[0]) % k == 0 and (x[1]-y[1]) % k != 0:
            return k
    raise ValueError((x, y))


def symbolic(r):
    N0 = 4*(24+r)
    C, J, X = [], [], []
    for c, y, a, j, t, k, s, single in TABLE[r]:
        assert t >= 0 and k > 0 and (s in (-1, 1) or (s == t == 0 and k == 1))
        d = 2 if s else 0
        C.append((c, y, s, t, k))
        J.append((a, j, d, t, k))
        assert single == ((a, j) in ((0, 0), (12, N0//2)))
        for sign in ([1] if single else [1, -1]):
            offset, rem = divmod(y+sign*j, N0)
            X.append((c+sign*a-24*offset, rem, s+sign*d, t, k))
    stats = [0, 0, 0, 0]
    for P, A, B in ((C, 24, N0), (J, 12, N0//2+1), (X, 24, N0)):
        if P is not C:
            assert (sum(x[3] for x in P), sum(x[4] for x in P)) == (A, B)
        for p in P:
            lo, hi = bounds(p)
            assert min(lo) >= 0 and hi[0] <= A and hi[1] < B
            assert p[2] or (p[3], p[4]) == (0, 1)
        for x, y in itertools.combinations(P, 2):
            stats[category(x, y)] += 1
    return len(C), len(X), stats[0], stats[2], stats[3]


def check_tables():
    text = (BASE.parent / "writeup" / "main.md").read_text("utf8")
    sections = text.split("## Appendix A")[1:]
    assert len(sections) == 3
    for r in range(6):
        block = sections[r//2].split("## Appendix B")[0]
        parsed = [line.strip("|").split("|") for line in block.splitlines()
                  if line.startswith("|")][3:]
        start = 7*(r % 2)
        data = [tuple(int(v) for v in cols[start:start+7]) for cols in parsed
                if cols[start].strip()]
        assert data == [row[:7] for row in TABLE[r]]
    block = text.split("## Appendix B")[1]
    lines = [v.strip("|").split("|") for v in block.splitlines() if v.startswith("|")][2:]
    assert {int(k):list(map(int, t.split())) for k, t in lines} == SMALL


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Disable Python optimization to run checks")
    if len(sys.argv) > 1:
        n = int(sys.argv[1])
        check(n)
        print(*centers(n))
    else:
        check_tables()
        print("r  rows  endpoint-runs  separated  mod-2  mod-3")
        for residue in range(6):
            print(residue, *symbolic(residue))
        for n in range(3, 606):
            check(n)
        print("PASS. Six symbolic certificates and 603 direct checks of C_(4n).")
