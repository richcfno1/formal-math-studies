"""Independent finite illustration. Tables printed by the Lean generator writeTable, in X, Y, Z order."""
from itertools import permutations, product
from math import factorial

rows = (
    "012021122102122112220022",
    "012021221122212210212200",
    "120210222201000000001010",
    "120210000000022220100101",
    "201102100100211001112001",
    "201102110011110010021002",
)

def test(table, expected):
    assert len(set(table)) == 6 and all(len(r) == 24 for r in table)
    r = tuple(range(6))
    q = (factorial(len(r)) ** 2).bit_length()
    # The tensor entry after repeating each column q times is 2^(q * violations).
    T = {}
    for i, j, k in product(r, repeat=3):
        violations = sum(((a == "0") + (b == "1") + (c == "2")) == 2
                         for a, b, c in zip(table[i], table[j], table[k]))
        T[i, j, k] = 1 << (q * violations)
    P = list(permutations(r))
    witnesses, total = [], 0
    for g, h in product(P, repeat=2):
        if r == g == h:
            continue
        value = 1
        for i in r:
            value *= T[i, g[i], h[i]]
        total += value
        if value == 1:
            witnesses.append((g, h))
    residue = total % (1 << q)
    assert residue == len(witnesses) == expected
    print(f"bottom right = {table[-1][-1]}, pairs checked = {len(P)**2-1}, q = {q}")
    print(f"off-permanent mod {1<<q} = {residue}, strong = {not witnesses}")
    for g, h in witnesses:
        print(f"witness with first permutation fixed: {g}, {h}")

if __name__ == "__main__":
    test(rows, 1)
    test((*rows[:-1], rows[-1][:-1] + "0"), 0)
