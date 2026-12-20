"""Generate Limit/Uniform/C5.lean through C26.lean from binary.py.

Run `python scripts/generate_uniform.py` to write missing or changed
modules, or add `--check` to compare them without writing. The independent
option `--appendix` checks the table in the technical note as well.
Only the Python 3.9+ standard library is needed. Lean verifies the generated
data, including the bit-plane recurrences, using decide +kernel.
"""

import argparse
from pathlib import Path
import re

from binary import BINARY, decode


ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "lean" / "Limit" / "Uniform"
SIZES = range(5, 27)


def pack(bits):
    """Lean reads position zero at the least significant bit."""
    return hex(int(bits[::-1], 2))


def planes(n, word):
    """Track the visible head and hidden slot, one plane per letter bit."""
    state = list(range(n))
    visible, hidden = [], []
    for b in word:
        visible.append(state[0])
        hidden.append(state[-1])
        if b == "0":
            state = state[1:-1] + [state[0], state[-1]]
        else:
            state = state[1:] + [state[0]]
    visible.extend(state[:-1])
    hidden.append(state[-1])

    def plane(values, j):
        return pack("".join(str((x >> j) & 1) for x in values))

    entries = [f"⟨{plane(visible, j)}, {plane(hidden, j)}⟩"
               for j in range((n - 1).bit_length())]
    return "[" + ",\n  ".join(entries) + "]"


def inverse_relabelling(n, blocks):
    """Find the conjugating permutation pi and encode pi^{-1} in five-bit fields."""
    zero, one = (decode(w, n)[0] for w in blocks)
    for start in range(n):
        pi = [start]
        for _ in range(n - 1):
            pi.append(one[pi[-1]])
        if (len(set(pi)) == n and one[pi[-1]] == start
                and [zero[t] for t in pi] == pi[1:-1] + [pi[0], pi[-1]]):
            return hex(sum(i << (5 * k) for i, k in enumerate(pi)))
    raise ValueError(f"No conjugating permutation for n = {n}")


def module(n):
    blocks = BINARY[n]
    q = len(blocks[0])
    assert len(blocks[1]) == q
    seed = "01" * n if n % 2 == 0 else ("01" * (n // 2) + "1") * 2
    rel = inverse_relabelling(n, blocks)

    def expand(word):
        return "".join(blocks[int(b)] for b in word)

    text = f"""import Limit.Uniform.Cert
/-!
Binary substitution certificate for n = {n}. The integers in config{n}
represent the seed, two blocks and inverse relabelling, low digits first.
The plane data are checked against the substitution by the Lean kernel.
-/
namespace Uniform

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

def config{n} : Config :=
  ⟨{n-1}, {q}, {2*n}, {pack(seed)}, {pack(blocks[0])}, {pack(blocks[1])}, {rel}⟩

private theorem alg : config{n}.Algebra := by
  constructor <;> decide +kernel

private theorem synced : config{n}.syncTest = true := by
  decide +kernel

private theorem localOk : config{n}.avoidsTest = true := by
  decide +kernel
"""
    tests = [
        ("baseTest", seed * 3),
        ("firstTest", expand(seed) * 3),
        ("pairTest false true", expand(expand("01"))),
        ("pairTest true false", expand(expand("10"))),
        ("pairTest true true", expand(expand("11"))),
    ]
    for k, (predicate, word) in enumerate(tests):
        text += f"""
private def p{k} : List Plane :=
  {planes(n, word)}

private theorem t{k} : config{n}.{predicate} p{k} = true := by
  decide +kernel
"""
    text += f"""
theorem checked{n} : config{n}.Checked :=
  ⟨alg, synced, localOk, ⟨_, t0⟩, ⟨_, t1⟩, ⟨_, t2⟩, ⟨_, t3⟩, ⟨_, t4⟩⟩

end Uniform
"""
    # Reproduce the original Windows sources byte for byte on every platform.
    return text.encode("utf-8")


def check_appendix(lang):
    """Read Appendix A in the note's most-significant-bit-first convention."""
    paper = (ROOT / "writeup" / f"{lang}.md").read_text(encoding="utf-8")
    rows = re.findall(r"^\| (\d+) \| (\d+) \| `([0-9A-F]+)` \| `([0-9A-F]+)` \|\s*$",
                      paper, re.MULTILINE)
    if [int(row[0]) for row in rows] != list(SIZES):
        raise ValueError(f"Expected one table row per alphabet size in {lang}.md")
    for size, width, x, y in rows:
        words = tuple(format(int(v, 16), f"0{int(width)}b") for v in (x, y))
        if words != BINARY[int(size)] or int(width) != len(words[0]):
            raise ValueError(f"Table mismatch in {lang}.md for n = {size}")
    print(f"{lang}.md: {len(rows)} matching rows")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    parser.add_argument("--appendix", action="store_true", help="verify the block table")
    args = parser.parse_args()
    if args.appendix:
        check_appendix("main")
    if not args.check:
        OUT.mkdir(parents=True, exist_ok=True)
    changed = []
    for n in SIZES:
        path = OUT / f"C{n}.lean"
        data = module(n)
        if not path.is_file() or path.read_bytes() != data:
            changed.append(path.name)
            if not args.check:
                path.write_bytes(data)
    if args.check and changed:
        raise SystemExit("Missing or changed modules: " + ", ".join(changed))
    print(f"Verified {len(SIZES)} modules, updated {len(changed)}.")


if __name__ == "__main__":
    main()
