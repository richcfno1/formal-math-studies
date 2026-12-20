"""Discovery of the Moore machine and generation of Lean numeral certificates.
No output of this script is trusted by the proof.  Python 3.10+, standard library.
"""
from functools import lru_cache
from pathlib import Path
import sys
import re

def mex(*values):
    return min({0,1,2} - set(values))

@lru_cache(None)
def guess(s):
    """Ground samples by rotating a word with the marked origin omitted."""
    if '111' in s:
        return 3
    options=[]
    if len(s)>=3 and s[2]=='1':
        options.append(guess(s[3:]+'0'+s[:2]))
    if s.endswith('1'):
        options.append(guess('0'+s[:-1]))
    return mex(*options)

def closure(start,step):
    X=[start]
    index={start:0}
    T=[]
    for x in X:
        row=[]
        for y in step(x):
            if y not in index:
                index[y]=len(X)
                X.append(y)
            row.append(index[y])
        T.append(row)
    return X,T

def words(n):
    return [bin(i)[3:] for i in range(1,2<<n)]

def sparse():
    tests=words(9)
    def row(w):
        return bytes(guess(w+y) for y in tests)
    representatives={row(''):''}
    def step(q):
        for b in '01':
            w=representatives[q]+b
            z=row(w)
            representatives.setdefault(z,w)
            yield z
    X,T=closure(row(''),step)
    return [v[0] for v in X],T

def read(E,q,w):
    for b in w:
        q=E[q][int(b)]
    return q

def dense(Y,T):
    # The histories H begin and end with 0 and contain no 111.
    start=tuple(read(T,0,'1'*j+'0') for j in range(3))
    V,B=closure(start,lambda u:[tuple(read(T,v,'1'*j+'0') for v in u) for j in range(3)])
    W=[tuple(tuple(Y[read(T,v[k],'1'*j)] for j in range(3)) for v in V) for k in range(3)]
    def advance(v,j):
        options=[W[-3][B[v][j]][2]]
        if j>0:
            back=[W[-2][B[B[v][j-1]][0]][1]]
            if j>1:
                back.append(mex(W[-1][B[B[B[v][0]][0]][0]][0]))
            options.append(mex(*back))
        return mex(*options)
    while True:
        W.append(tuple(tuple(advance(v,j) for j in range(3)) for v in range(len(V))))
        seq=[W[r:r+3] for r in range(len(W)-3)]
        if W[-3:] in seq:
            tail=seq.index(W[-3:])
            period=len(W)-3-tail
            break
    print("Sample states",len(T),"history triples",len(V),"tail",tail,"period",period)
    def G(k,v,j):
        return W[k if k<tail else (k-tail)%period+tail][v][j]
    def mono(i,k):
        if i>=3:
            return k%2
        if k<3-i:
            return guess('0'*i+'1'*k)
        return mex(G(k+i-3,[0,B[0][0],B[B[0][0]][0]][i],2-i),mono(i+1,k-1))
    def guided(i,k,v,j):
        if i>=3:
            return j%2
        if i==0:
            return G(k,v,j)
        y=[v,B[v][j],B[B[v][j]][0]][i]
        options=[G(k+i-3,B[y][0],2-i)]
        if j:
            options.append(guided(i+1,k,v,j-1))
        return mex(*options)
    def step(s):
        c,*u=s
        if c=='I':
            i,k=u
            if k==0:
                d=('I',min(i+1,3),0)
            elif i>=3:
                d=('P',0)
            elif k<3:
                d=('S',read(T,0,'0'*i+'1'*k+'0'))
            else:
                d=('D',i,k,0,0)
            return [d,('I',i,k+1 if k<tail+period+2 else tail+3)]
        if c=='P':
            return [('P',0),('P',1-u[0])]
        if c=='S':
            return [('S',t) if Y[t]!=3 else ('E',) for t in T[u[0]]]
        if c=='D':
            i,k,v,j=u
            return [('D',i,k,B[v][j],0),('D',i,k,v,j+1) if j<2 else ('E',)]
        return [s,s]
    def value(s):
        f={'I':mono,'P':lambda x:x,'E':lambda:3,'S':lambda v:Y[v],'D':guided}
        return f[s[0]](*s[1:])
    X,D=closure(('I',0,0),step)
    print("Before refinement",len(X))
    return [value(x) for x in X],D

def minimize(Y,T):
    classes=Y
    while True:
        rep={}
        new=[]
        for k,(a,b) in enumerate(T):
            key=(classes[k],classes[a],classes[b])
            new.append(rep.setdefault(key,len(rep)))
        if new==classes:
            break
        classes=new
    first=[classes.index(i) for i in range(len(rep))]
    Q,E=closure(classes[0],lambda k:[classes[q] for q in T[first[k]]])
    return [Y[first[q]] for q in Q],E

def tracks(E,p):
    seed=(read(E,0,p),read(E,0,'0'+p),0)
    return closure(seed,lambda v:[tuple(E[w][x] for w in v) for x in (0,1)])

def pack(rows,width):
    assert all(all(0<=x<1024 for x in row) for row in rows)
    return sum(x<<(width*i+10*j) for i,row in enumerate(rows) for j,x in enumerate(row))

def monitor(q,b):
    if q==8 or q==3:
        return q
    if q<3:
        return 4 if b else q+1
    if b:
        return 4 if q==4 else q+1
    return 5

def monitor_rows(A,E):
    coords,_=closure((0,0),lambda s:[(E[s[0]][b],monitor(s[1],b)) for b in (0,1)])
    rows=dict(coords)
    assert len(coords)==len(rows)==len(A)
    assert all((A[x]==3)==(y==8) for x,y in coords)
    return sum(rows[j]<<(4*j) for j in range(len(A)))

def make():
    A,E=minimize(*dense(*sparse()))
    print("States",len(A))
    assert len(A)==722 and max(A)<=3
    rows=[(*v,g) for v,g in zip(E,A)]
    out=["/- Generated by scripts/generate.py. All entries checked in Lean. -/",
         "namespace Backward","",f"def machine : Nat := 0x{pack(rows,22):x}",""]
    out.extend([f"def monitorRows : Nat := 0x{monitor_rows(A,E):x}",""])
    counts=[]
    for p in words(3)[-8:]:
        R,D=tracks(E,p)
        values=[(*v,*t) for v,t in zip(R,D)]
        counts.append(len(R))
        out.extend([f"def n{p} : Nat := {len(R)}",f"def t{p} : Nat := 0x{pack(values,50):x}",""])
    print("Rows",counts,"total",sum(counts))
    out.extend(["end Backward",""])
    return '\n'.join(out).encode()

if __name__=='__main__':
    path=Path(__file__).resolve().parents[1]/'lean'/'Tables.lean'
    data=make()
    if sys.argv[1:]==['--write']:
        path.write_bytes(data)
    elif re.sub(
        r"^/- Generated by [a-z]+/generate[.]py[.]",
        "/- Generated by scripts/generate.py.",
        path.read_text(encoding="utf-8-sig"),
        count=1,
    ) != data.decode():
        raise SystemExit("Different certificate. Check the generator and Tables.lean.")
    else:
        print("PASS. Generated Lean source agrees after normalizing the generator path and line endings.")
