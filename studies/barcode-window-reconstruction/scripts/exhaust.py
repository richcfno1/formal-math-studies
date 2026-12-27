"""Compare full fibres from direct interval enumeration to the formulas."""
from collections import defaultdict
from itertools import combinations_with_replacement


def check(n):
    cells = [(i, j) for i in range(n) for j in range(i, n)]
    ranks = set()
    total = 0
    for size in range(5):
        for bars in combinations_with_replacement(cells, size):
            row = tuple(sum(a <= i and j <= b for a, b in bars) for i, j in cells)
            r = dict(zip(cells, row))
            assert size == sum(r[i, i] - r.get((i, i+1), 0) for i in range(n))
            ranks.add(row)
            total += 1
    assert len(ranks) == total
    groups = ambiguous = 0
    for w in range(n):
        fibres = defaultdict(set)
        for row in ranks:
            key = tuple(v for (i, j), v in zip(cells, row) if j-i <= w+1)
            fibres[key].add(row)
        for rows in fibres.values():
            groups += 1
            ambiguous += len(rows) > 1
            known = {c: v for c, v in zip(cells, next(iter(rows))) if c[1]-c[0] <= w+1}
            low, high = dict(known), dict(known)
            for i, j in reversed(cells):
                if (i, j) in known:
                    continue
                low[i, j] = max(0, low[i+1, j] + known[i, i+w+1] - known[i+1, i+w+1])
                high[i, j] = min(high[i+1, j], known[i, i+w+1])
            l, u = (tuple(t[c] for c in cells) for t in (low, high))
            assert l in rows and u in rows
            for ix, (a, b) in enumerate(zip(l, u)):
                assert {r[ix] for r in rows} == set(range(a, b+1))
            width = max(b-a for a, b in zip(l, u))
            for s in range(width+2):
                for row in rows:
                    assert tuple(max(a, b-s) for a, b in zip(l, row)) in rows
                centres = {row for row in rows if all(
                    abs(x-y) <= s for r in rows for x, y in zip(row, r))}
                assert bool(centres) == (2*s >= width)
                if centres:
                    z = tuple(max(a, b-s) for a, b in zip(l, u))
                    assert z in centres
                    assert all(x <= y for r in centres for x, y in zip(z, r))
    print(f"n={n} barcodes={total} fibres={groups} ambiguous={ambiguous}")


if __name__ == "__main__":
    for length in range(1, 7):
        check(length)
