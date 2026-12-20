"""Finite certificates for the strict overlap bound on 5 to 26 letters.

Python 3.9+ standard library only, no file inputs. Run without -O.
For 15..26 the binary morphisms are the numerical data of Currie and
Rampersad, arXiv:0905.1129, p. 2. For n = 5 use the new length-32 pair found in scripts/five.py.
"""
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O so certificate assertions are checked.")

BINARY = {
    5: ("10101101101010101101101101010101",
         "10110110110101011011011011011010"),
    6: ("010101101010110110101",
         "010110101101101011011"),
    7: ("0110110110110101101101101010",
         "1010110110110101101101101101"),
    8: ("0101011010110101101010101011",
         "0101010110110110101011011011"),
    9: ("0110110101010101101101010110110",
         "1010110110110101101011010101101"),
    10: ("0101010101101011011011010101011011011011",
         "0101010110101011010101010101101011011011"),
    11: ("0101010101011011010110101101010101101101",
         "0101010101010110110110110110110101011011"),
    12: ("01011011011010110101010101011011011010110101",
         "01010101011011011011010110110101011011011011"),
    13: ("0101010110101101101101101101101101011010101101101",
         "0101011010101101101010101101101011011010101011011"),
    14: ("0101010101101011011011010101010101010110101101101011",
         "0101010101011011011011011011010101010101101101101011"),
    15: ("01101101011011011011010101101010110110110110110101101101",
         "10101011011011010110101101101011010110110110101101010101"),
    16: ("101010110110110101101101101010101010101010110101010101010101",
         "011010110110110110101101101010110110101010110101010101010101"),
    17: ("1010101010101010101101101011011010101010101011010110110110101101",
         "1010101010101010101101101101101010101010110110110110110110110110"),
    18: ("10101010101101101101010110110101011011011010101011010110110101010101",
         "01101010101101101010110110110101011011011010101011010101010101010101"),
    19: ("101010101010101010101101101010110110101010101010101101011010110110101101",
         "101010101010101010101101101011011010101010101011011011011010110110110110"),
    20: ("1010101010101010101011011011010101010101011011011011011010110101011011010101",
         "1010101010101010101011011011010101101101011011011011010110110101011011010110"),
    21: ("101010101010101010101011011010101010101101101010101010110110110110101010101010101101",
         "101010101010101010101011011010101010110110101010101010110101101010101010101010110110"),
    22: ("101010101010101010101011010101010101010101010101101101101101101011011011011011010101",
         "101010101010101010101011010101010101011011010101101101101101011011011011011011010110"),
    23: ("1010101010101010101010101010101010101011011010110110110110101011010110110110110110101101",
         "1010101010101010101010101010101010101101101010110110110110110110110110110110110110110110"),
    24: ("10101010101010101010101011010101101101010101010101011010101010110110101101101101011011010101",
         "10101010101010101010101011010101101101010110110101011010101010110101101101101101011011010110"),
    25: ("101010101010101010101010101011011010101011011010110110110101101101011010101010101011011010110110",
         "101010101010101010101010101011011010101010110110110110110101101101101101101010101011011010101101"),
    26: ("1010101010101010101010101011010101010101101101010101010110110110101101011010110110110110110110110101",
         "1010101010101010101010101011010101010101101101101101010110110110101101010110110110110110110110110110"),
}

def decode(word,n):
    """Return the final state and the linear decoding including its final window."""
    state = tuple(range(n))
    letters = []
    for b in word:
        letters.append(state[0])
        if b == "0":
            state = state[1:-1]+(state[0],state[-1])
        else:
            assert b == "1"
            state = state[1:]+state[:1]
    return state, tuple(letters)+state[:-1]

def check_windows(letters,n,starts,stop):
    """For 0 <= i < starts and 0 < p < stop compare length 1+cap(n-1,p).
    Bit i of plane j equals bit j of the letter at i. A single bitwise
    operation can therefore check many starting positions in parallel.
    """
    assert all(0 <= x < n for x in letters)
    planes = [int(''.join(str((x>>j)&1) for x in reversed(letters)),2)
              for j in range((n-1).bit_length())]
    start_mask = (1<<starts)-1
    for p in range(1,stop):
        length = 1+((p-1)//(n-1) if p != n-1 else 1)
        assert starts-1+p+length <= len(letters)
        # Bit i is initially 1 iff letters i and i+p agree.
        mask = (1<<(len(letters)-p))-1
        for plane in planes:
            mask &= ~(plane ^ (plane>>p))
        size = 1
        while size < length:
            # Intersect two matching windows to extend size by h <= size.
            h = min(size,length-size)
            mask &= mask>>h
            size += h
        assert (mask & start_mask) == 0, (n,p)

def check_binary(n,phi):
    q = len(phi[0])
    a = n-1
    assert len(phi[1]) == q and phi[0] != phi[1] and q >= 2
    def expand(w):
        return ''.join(phi[int(b)] for b in w)
    # Find pi satisfying m(phi(b)) o pi = pi o tau_b.
    z,o = (decode(w,n)[0] for w in phi)
    for start in range(n):
        pi = [start]
        for _ in range(n-1):
            pi.append(o[pi[-1]])
        if (len(set(pi)) == n and o[pi[-1]] == start and
                [z[t] for t in pi] == pi[1:-1]+[pi[0],pi[-1]]):
            break
    else:
        raise AssertionError(("conjugacy",n))
    # Unique starting offset for every factor of length 2q.
    offsets = {}
    for triple in product("01",repeat=3):
        bits = expand(triple)
        for i in range(q):
            assert offsets.setdefault(bits[i:i+2*q],i) == i
    seed = "01"*n if n%2 == 0 else ("01"*(n//2)+"1")*2
    allowed = ("01","10","11")
    assert "00" not in seed*2
    assert all("00" not in expand(pair) for pair in allowed)
    # Certify all nonzero shifts below the period for the first two words.
    for w in (seed,expand(seed)):
        assert decode(w,n)[0] == tuple(range(n))
        check_windows(decode(w*3,n)[1],n,len(w),len(w))
    # For later words use the two-level image of each allowed pair.
    limit = a*(a+2*q)
    for pair in allowed:
        check_windows(decode(expand(expand(pair)),n)[1],n,q*q,limit)
    print("n =",n,"q =",q,"short periods <",limit,"pi =",pi)

if __name__ == "__main__":
    assert set(BINARY) == set(range(5,27))
    for n in range(5,27):
        check_binary(n,BINARY[n])
    print("All 22 binary substitution certificates passed.")
