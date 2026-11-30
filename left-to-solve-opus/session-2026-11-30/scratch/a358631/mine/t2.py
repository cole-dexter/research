from lean import *
from functools import lru_cache
from math import comb, factorial
@lru_cache(maxsize=None)
def a(n):
    if n==0: return 1
    if n%2: return a(n//2)
    h=n//2; return a(h)+a(h-2**padic2(h))
# fuel agreement
assert all(a(n)==A347205(n) for n in range(3000))
# Step5 key identity: generic and all-ones decomposition of a(2^m(2n+1))
cnt=0
for n in range(1,1<<13):
    L=nlog2(n); A=n-2**L; w=wt(n)
    allones = (A&(A+1))==0
    for m in range(0,7):
        lhs=a(2**m*(2*n+1))
        if allones:
            t=wt(A)
            assert lhs==comb(t+2+m,t+2)+(L-t)*comb(t+1+m,t+1)
        else:
            l=nlog2(A)
            assert lhs==(L-l)*a(2**m*(2*A+1))+a(2**m*(2*b2(A)+1)),(n,m)
        cnt+=1
print('step5 identity ok',cnt)
# Lemma B extended
for j in range(0,9):
    for z in range(0,10):
        for y in range(0,2**z, max(1,2**z//200)):
            assert a(2**(z+1)*(2**(j+1)-1)+y)==a(2**(z+1)*(2**j-1)+y)+a(2**z*(2**(j+1)-1)+y)
print('B ok')
# H closed form, larger n via DP over weights
def C(n,k): return comb(n,k) if 0<=k<=n else 0
for n in range(0,15):
    for j in range(0,4):
        H={}
        for k in range(2**n):
            H[wt(k)]=H.get(wt(k),0)+a(2**j*k)
        for w in range(1,n+1):
            assert H[w]==C(n,w)*C(n+j,w)-C(n,w+1)*C(n+j,w-1)
print('H ok')
# conj3 up to n=16 via formula sum (w+1)!(a(k)+a(2k))
a52=A052852(25)
for n in range(0,17):
    S=sum(factorial(wt(k)+1)*(a(k)+a(2*k)) for k in range(2**n))
    assert S==2*a52[n+1]
    assert S==2*sum(factorial(w)*C(n,w)*C(n+2,w) for w in range(n+1))
print('conj3 formula ok')
