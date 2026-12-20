"""Encode finite clock witnesses as little-endian integers. No solver required."""
from pathlib import Path
import argparse
home=Path(__file__).resolve().parents[1]/"lean"
masks={
 6:(6,[1,2,7,50,13,47]),
 7:(7,[23,21,7,118,57,11,1]),
 8:(7,[1,85,19,23,25,49,1,3]),
 9:(7,[1,3,126,121,13,47,2,1,64]),
 10:(7,[1,3,41,39,29,1,3,32,1,64]),
 11:(8,[1,129,79,70,203,225,35,2,177,1,2]),
 12:(8,[255,255,253,255,255,253,93,63,121,205,47,1])}
def color(n,t):
 m,table=masks[n]
 v=t%(n+1)
 if v==0:return 0
 z=(t//n+n-t%n)//(n+1)
 return (z & table[v-1]).bit_count()%2
def make(n):
 m,table=masks[n]
 T=2**m
 P=n*(n+1)*T
 b=int(''.join(str(color(n,i)) for i in reversed(range(P))),2)
 return f"""import URT.Cert

namespace URT.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def value{n} : Nat := {hex(b)}

private theorem ok{n} : certify {n} {T} value{n} = true := by decide +kernel

def base{n} : Base {n} (2^{m}) := finite (by decide) ok{n}

end URT.Finite
"""
if __name__ == "__main__":
 parser=argparse.ArgumentParser(description=__doc__)
 mode=parser.add_mutually_exclusive_group()
 mode.add_argument("--check", action="store_true", help="compare with the Lean sources (default)")
 mode.add_argument("--write", action="store_true", help="replace files under lean/URT/Finite")
 args=parser.parse_args()
 for n in masks:
  p=home/f"URT/Finite/C{n}.lean"
  text=make(n)
  if args.write:
   p.parent.mkdir(exist_ok=True,parents=True)
   p.write_bytes(text.encode("utf8"))
  elif p.read_text(encoding="utf8")!=text:
   raise ValueError(f"Generated source mismatch in {p}")
 print("Regenerated" if args.write else "Checked",len(masks),"finite clock certificates.")
