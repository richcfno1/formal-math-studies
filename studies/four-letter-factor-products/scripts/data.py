"""Recreate the packed tables and the short-period certificates for Products.
A check uses Python only to compare source bytes. Lean verifies the tables."""
from pathlib import Path
# Compare by default. Only --write replaces Lean sources with regenerated data.
import sys
ROOT=Path(__file__).resolve().parents[1]
def save(name,s):
    path=ROOT/"lean"/"Products"/name
    if "--write" not in sys.argv:
        assert path.read_text("utf8")==s, name
    else:path.write_bytes(s.encode("utf8"))
f=["01","24","36","13","50","62","45"]
g=['3212313020313212010301232010231321020301232013212010231030213010203132103201', '3212010231321020301231032010203132120103021301232010231301230213010232103201', '3212313020313212320102313210203012320132103021301020301230212031301023103201', '3212010301232010231302031321201030213010232013210301232010231321020301230201', '3212010302130123103201020313212010301232013210302130123201020313210301230201', '3212010302130102321030123201023130123103201020313212010231030212030123103201', '3212010301232013210302130123103201020313212320102313012302013212030123103201']
assert all(len(v)==76 for v in g) and len(g)==7
edges={"01"}
while True:
    more={v for v in f}|{f[int(x)][1]+f[int(y)][0] for x,y in edges}
    if more==edges:break
    edges|=more
edges=sorted(edges)
assert len(edges)==21
def app(m,w):return "".join(m[int(i)] for i in w)
def val(B,w):return sum(int(c)*B**i for i,c in enumerate(w))
def lows(B,v):return "0x%x"%val(B,v)
def fmt(L):return "["+",\n  ".join(L)+"]"
s="""import Products.Finite

namespace Products.Data
open Finite

"""
src=[app(f,app(f,app(f,e))) for e in edges]
tgt=[app(g,e) for e in edges]
s+="def edges : List (Fin 7 × Fin 7) := "+fmt([f"({u},{v})" for u,v in edges])+"\n\n"
s+="def small : List Nat := "+fmt([lows(8,w) for w in src])+"\n\n"
s+="def large : List Nat := "+fmt([lows(4,w) for w in tgt])+"\n\n"
s+="def first : Fin 7 → Nat\n"+"".join(f"  | {i} => {lows(8,w)}\n" for i,w in enumerate(f))+"\n"
s+="def second : Fin 7 → Nat\n"+"".join(f"  | {i} => {lows(4,w)}\n" for i,w in enumerate(g))+"\n"
s+="end Products.Data\n"
save("Data.lean",s)
def alignment(B,W,h,r,sym):
    q=len(W[0])//2
    D={}
    for w in W:
        for i in range(q):
            z=val(B,w[i:i+h])
            assert D.setdefault(z,i%r)==i%r
    for M in range(max(len(D),len(D)**2//32),500000):
        T={}
        if all(T.setdefault(z%M,c)==c for z,c in D.items()):break
    else:raise ArithmeticError("hash")
    print(sym,len(D),M)
    d=(r-1).bit_length()
    bits=sum(c<<(d*z) for z,c in T.items())
    z="import Products.Data\n\nnamespace Products.Data\nopen Finite\n\n"
    z+="set_option maxHeartbeats 10000000\nset_option maxRecDepth 4000\n\n"
    z+=f"def {sym}Phase (v : Nat) := (0x{bits:x} >>> ({d}*(v%{M}))) % {1<<d}\n\n"
    z+=f"theorem {sym}Syn : syncCheck {B} {q} {h} {r} {sym} {sym}Phase = true := by decide +kernel\n\n"
    save(sym.capitalize()+"Sync.lean",z+"end Products.Data\n")
def table(p,B,W,m):
    q=len(W[0])//2
    E={val(B,w[i:i+p+1]) for w in W for i in range(q) if w[i]==w[i+p]}
    rows=[]
    for v in E:
        line=[]
        for _ in range(m):
            v=v//B+(v//B%B)*B**p
            line.append(v)
        assert any(t not in E for t in line), (p,v)
        rows.append(line)
    for M in range(max(1,2*len(E)),100000):
        cache={v%M for v in E}
        if all(any(t%M not in cache for t in line) for line in rows):break
    else:raise ArithmeticError(p)
    bits=sum(1<<k for k in cache)
    return M,bits
def tables(B,W,maxP,sym,term,periods):
    q=len(W[0])//2
    s="import Products.Data\n\nnamespace Products.Data\nopen Finite\n\n"
    s+="set_option maxHeartbeats 10000000\nset_option maxRecDepth 4000\n\n"
    s+=f"def {sym}Tab : Nat → Table\n"
    for p in range(1,maxP+1):
        M,bits=table(p,B,W,term(p))
        s+=f"  | {p} => ⟨{M}, 0x{bits:x}⟩\n"
    s+="  | _ => ⟨1,0⟩\n\n"
    s+=f"def {sym}Test (p : Nat) := passes {B} {q} p ({periods}) {sym} ({sym}Tab p)\n\n"
    for p in range(1,maxP+1):
        s+=f"private theorem h{p} : {sym}Test {p} = true := by decide +kernel\n"
    s+=f"\ntheorem {sym}Valid (p : Nat) (h0 : 0 < p) (hm : p ≤ {maxP}) : {sym}Test p = true := by\n"
    for p in range(1,maxP+1):
        s+=f"  by_cases e : p = {p}\n  · subst p; exact h{p}\n"
    s+="  omega\n\nend Products.Data\n"
    save(sym.capitalize()+"Tables.lean",s)
alignment(8,src,4,2,"small")
alignment(4,tgt,30,76,"large")
tables(8,src,7,"small",lambda p:(p-1)//2,"(p-1)/2")
tables(4,tgt,57,"large",lambda p:p//2,"p/2")
print("Verified 21 edges and both finite data sets.")
