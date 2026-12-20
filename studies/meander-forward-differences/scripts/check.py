"""Independent exact checks by recurrence, differencing and binomial sums."""
from math import comb

A=[1,1]
for n in range(1,850):
    u,r=divmod(3*(n-1)*A[-2],n+1)
    assert not r
    A.append(2*A[-1]+u)
print('A[0:10]',A[:10])

def row(n,k):
    # Constant term of (1+u/2)(1+u)^n u^k, u=z+1/z.
    return sum(comb(n,j)*comb(k+j,(k+j)//2) for j in range(n+1))

tests=0
for k in range(513):
    j=0
    while k>4*2**j:j+=1
    for n in (0,1,2,3,4,10,21,24,40):
        assert row(n,k)==A[n+1]
    if k==4:
        print('D4[0:10]',A[:10])
        assert A[2]*A[4]-A[3]**2==-20
    fails=[]
    for n in range(1,301):
        gap=A[n]*A[n+2]-A[n+1]**2
        if min(A[n],gap)<=0:fails.append(n)
        m=4*(n-1+k)+1
        if 96*(m+2)**3<2**(n-1) or n>=29+3*j:
            assert min(gap,A[n])>0
            tests+=1
        if k==4 and n>=3:assert min(gap,A[n])>0
    if k in (0,1,2,3,4,5,8,16,32,64,128,256,512):
        print('order',k,'guaranteed from',29+3*j,'failures through 300:',fails)
    A=[v-u for u,v in zip(A,A[1:])]
print('PASS',tests,'positive strict cases in the proven region')
