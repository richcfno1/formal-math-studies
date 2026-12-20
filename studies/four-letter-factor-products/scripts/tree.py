"""Find a lower-bound certificate by breadth of prefix and period at most 10.
Lean checks every branch, including symmetry-equivalent branches."""
from pathlib import Path
# Compare by default. Only --write replaces Lean sources with regenerated data.
import sys
ROOT=Path(__file__).resolve().parents[1]
def witness(w):
    for p in range(1,min(len(w),11)):
        h=(p+1)//2
        for r in range(h+1):
            for x in range(len(w)-p-r+1):
                a=w[x:x+p]
                if w[x+p:x+p+r]!=a[:r]:continue
                b=a[r:]+a[:r]
                y=w.find(b+b[:h-r])
                if y>=0:return x,y,p+r,p+h-r,p
leaves=inside=height=0
periods=set()
def tree(w):
    global leaves,inside,height
    height=max(height,len(w))
    if len(w)>19:raise ArithmeticError(w)
    z=witness(w)
    if z is not None:
        periods.add(z[-1])
        leaves+=1
        return "(stop "+" ".join(map(str,z))+")"
    inside+=1
    return "(more "+" ".join(tree(w+c) for c in "0123")+")"
normal=tree("012")
print("Canonical branch",inside,leaves,height,sorted(periods))
inside=leaves=0
root=tree("")
print("Full certificate",inside,leaves,height,sorted(periods))
body="""import Products.Prune

namespace Products.Prune
open Tree

set_option maxRecDepth 5000
set_option maxHeartbeats 10000000

private def normal : Tree := """+normal+"""

private def root : Tree := """+root.replace(normal,"normal")+"""

private theorem checked : root.check [] = true := by decide +kernel

theorem two (w : Word Four) : Base w :=
  sound root (by intro i hi; simp at hi) checked

end Products.Prune
"""
dest=ROOT/"lean"/"Products"/"Tree.lean"
if "--write" not in sys.argv:assert dest.read_text("utf8")==body
else:dest.write_bytes(body.encode("utf8"))
