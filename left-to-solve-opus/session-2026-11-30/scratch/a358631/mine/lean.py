import sys
from functools import lru_cache
sys.setrecursionlimit(1000000)
def tsub(a,b): return a-b if a>=b else 0
def nlog2(n): return n.bit_length()-1 if n>=1 else 0   # Nat.log 2 0 = 0
def wt(n):
    s=0
    while n>0: s+=n%2; n//=2
    return s
def b1(n):
    if 0<n and 0 < tsub(n, 2**nlog2(n)):
        return nlog2(tsub(n,2**nlog2(n)))+1
    return 0
def b2(n):
    if 0<n:
        x = tsub(tsub(3*2**nlog2(n), n),1)
        return n + (2**tsub(b1(x),1) if 0<b1(x) else 0)
    return 0
@lru_cache(maxsize=None)
def Pf(f,n,k):
    if f==0: return 0
    f=f-1
    if n==0 or k==1:
        return (1 if (n==0 and k<3) else 0) + (1 if (k==1 and 0<n) else 0)
    A = tsub(n, 2**nlog2(n))
    return (wt(A)+2)*Pf(f, A, tsub(k,1))*(tsub(nlog2(n), b1(n))+1) + Pf(f, b2(A), k)
def P(n,k): return Pf(n+1,n,k)
def T(n,k): return P(n, tsub(wt(n)+3, k))
def padic2(n):
    if n==0: return 0
    v=0
    while n%2==0: n//=2; v+=1
    return v
@lru_cache(maxsize=None)
def af(f,n):
    if f==0: return 0
    f-=1
    if n==0: return 1
    if n%2==1: return af(f, n//2)
    return af(f, n//2) + af(f, tsub(n//2, 2**padic2(n//2)))
def A347205(n): return af(n+1,n)
def A052852(N):
    a=[0,1]
    for n in range(N):
        a.append((2*n+4)*a[n+1] - (n*n+2*n)*a[n])
    return a
