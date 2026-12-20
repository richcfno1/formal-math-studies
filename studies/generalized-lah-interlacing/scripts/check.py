"""Directly enumerate ordered lists in blocks, grouped by minimum set."""
from collections import Counter
from itertools import permutations


def counts(n, r):
    hist = Counter()
    for order in permutations(range(1, n+1)):
        for mask in range(1 << (n-1)):
            blocks = []
            start = 0
            for j in range(1, n+1):
                if j == n or mask & (1 << (j-1)):
                    blocks.append(order[start:j])
                    start = j
            minima = tuple(map(min, blocks))
            if sorted(minima) == list(minima) and minima[:r] == tuple(range(1, r+1)):
                hist[minima] += 1
    return hist


def test():
    for r in range(1, 5):
        for n in range(r, 7):
            hist = counts(n,r)
            for l in range(1, 6):
                direct = [sum(v**l for t,v in hist.items() if len(t)==k) for k in range(n+1)]
                row = [int(k==r) for k in range(n+1)]
                for m in range(r, n):
                    row = [0]+[(m+k)**l*row[k]+row[k-1] for k in range(1, n+1)]
                assert direct == row
                if (l,r) == (2,2):
                    print(n,direct)
    print("Literal tuples and recurrence agree, 1 <= l <= 5, 1 <= r <= 4, r <= n <= 6.")


if __name__ == "__main__":
    test()
