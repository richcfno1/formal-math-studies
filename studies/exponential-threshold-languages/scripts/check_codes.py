"""Recheck the small-alphabet construction directly from the 40 rows, without reading Lean data.

The only operation shared with make_tables is merging overlapping test strings.
Coverage is rechecked here. Requires Python 3.10+ in normal (non -O) mode.
"""
import operator
from pathlib import Path
import sys
from make_tables import merge

if not __debug__:
    raise SystemExit("Use normal Python without -O so all assertions run.")


def decode(n, bits):
    state = bytes(range(n))
    output = bytearray()
    for bit in bits:
        output.append(state[0])
        if bit == '1':
            state = state[1:] + state[:1]
        else:
            state = state[1:-1] + state[:1] + state[-1:]
    return bytes(output) + state[:-1], state


def fold(mask, count, op):
    """Bit i combines entries i through i+count-1 inclusive."""
    if count == 1:
        return mask
    half = fold(mask, (count+1)//2, op)
    return op(half, half >> (count//2))


def pack(sequence):
    return int(''.join('1' if b else '0' for b in sequence)[::-1], 2)


def no_match(n, data, starts, limit, d, e):
    planes = [pack(x & (1 << digit) for x in data) for digit in range((n-1).bit_length())]
    for p in range(1, limit):
        t = e*p//d + 1
        assert starts.bit_length()-1 + p + t <= len(data)
        diff = 0
        for plane in planes:
            diff |= plane ^ (plane >> p)
        bad = starts & ~fold(diff, t, operator.or_)
        assert not bad, (n, p, (bad & -bad).bit_length()-1)


def separation(n, q, blocks, rho):
    a = n-1
    width = q+n
    modulus, count, correction = (n, 7, 3) if n < 24 else (8, 4, 1)
    full = (1 << (width*(width+1))) - 1

    def projection(bits, stride):
        mult = full // ((1 << stride)-1)
        seq = [rho[k] for k in decode(n, bits)[0]]
        labels = [mult*pack(x == j for x in seq) for j in range(9)]
        sectors = [mult*pack(modulus*x//n == j for x in seq) for j in range(modulus)]
        return mult*((1 << len(bits))-1), labels, sectors

    left = [projection(b, width) for b in blocks]
    right = [projection(b, width+1) for b in blocks]
    for active, x, sector_x in left:
        for active2, y, sector_y in right:
            allowed = active & active2
            for j in [0, 3, 6]:
                diff = 0
                for k in range(j, j+3):
                    diff |= x[k] ^ y[k]
                allowed &= fold(diff, a, operator.or_)
            differences = [
                sum(sector_x[(j+i-correction) % modulus] & sector_y[j] for j in range(modulus))
                for i in range(modulus)]
            for r in range(modulus):
                possible = 0
                for j in range(count):
                    possible |= differences[(r+j) % modulus]
                assert not (allowed & fold(possible, a, operator.and_)), (n, r)


def check(n, q, blocks):
    a = n-1
    d, e = (5, 2) if n == 4 else (a, 1)
    long = ((a+2*q+1)*d+e-1)//e
    limit = long if n < 17 else a*(a-1)
    span = q+1+limit+e*limit//d
    h = (span+q-1)//q if n < 17 else 5
    assert q >= a+10 and h <= q and h*q >= span
    assert [len(b) for b in blocks] == [q,q,q+1] and set(''.join(blocks)) == set('01')
    flow = [decode(n, b)[1] for b in blocks]
    f, = [i for i in range(n) if flow[0][i] == i]
    rho = [None]*n
    for i in range(n):
        f = flow[1][f]
        rho[f] = i
    assert set(rho) == set(range(n))
    for j, action in enumerate(flow):
        tau = decode(n, '1' if j == 1 else '0')[1]
        assert [rho[i] for i in action] == [tau[rho[i]] for i in range(n)]

    factors = set()
    for u,v in [(0,1),(1,0),(1,1),(1,2),(2,1)]:
        pair = blocks[u]+blocks[v]
        for i in range(len(blocks[u])):
            assert not pair.startswith(('00','111'),i)
            for j, b in enumerate(blocks):
                assert pair.startswith(b,i) == (i == 0 and u == j)
            factors.add(pair[i:i+h])

    seed = '01'*n if n%2 == 0 else ('01'*(n//2)+'1')*2
    def expand(s):
        return ''.join(blocks[int(t)] for t in s)
    if n < 17:
        seed = expand(seed)
    assert decode(n,seed)[1] == bytes(range(n))
    assert all(z not in seed*2 for z in ('00','111'))
    assert all((seed*2)[i:i+h] in factors for i in range(len(seed)))
    no_match(n,decode(n,seed*3)[0],(1<<len(seed))-1,len(seed),d,e)

    cases = factors | {s[:j]+'2'+s[j+1:] for s in factors for j,c in enumerate(s) if c=='0'}
    covered = set()
    text, starts = '', 0
    for run in merge(cases, h):
        for j in range(len(run)-h+1):
            pattern = run[j:j+h]
            covered.add(pattern)
            pos = len(text) + q*j + run[:j].count('2')
            starts |= ((1 << len(blocks[int(run[j])]))-1) << pos
        text += expand(run)
        if len(text) >= 96000:
            no_match(n, decode(n,text)[0], starts, limit, d, e)
            text, starts = '', 0
    if text:
        no_match(n, decode(n,text)[0], starts, limit, d, e)
    assert cases == covered
    if n >= 17:
        assert q+1 <= limit and long <= q*(2*a+6)
        separation(n, q, blocks, rho)
    print(f'n={n} q={q} H={h} C={limit} S={long} patterns={len(cases)} PASS',flush=True)


if __name__ == '__main__':
    rows = Path(__file__).with_name('substitutions.txt').read_text(encoding='ascii').splitlines()
    assert [int(s.split()[0]) for s in rows] == list(range(5,45))
    selected = set(map(int,sys.argv[1:]))
    for row in rows:
        n, q, *blocks = row.split()
        if not selected or int(n) in selected:
            check(int(n), int(q), blocks)
