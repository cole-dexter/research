import sys
from functools import lru_cache
from math import factorial
sys.setrecursionlimit(100000)

def log2(n):  # Nat.log 2 n
    return n.bit_length()-1 if n>0 else 0

def wt(n): return bin(n).count('1')

def b1(n):
    if n>0 and n - 2**log2(n) > 0:
        return log2(n - 2**log2(n)) + 1
    return 0

def b2(n):
    if n>0:
        x = 3*2**log2(n) - n - 1
        assert x >= 0
        B = b1(x)
        return n + (2**(B-1) if B>0 else 0)
    return 0

def Pf(f, n, k):
    if f == 0: return 0
    if n == 0 or k == 1:
        return (1 if (n==0 and k<3) else 0) + (1 if (k==1 and n>0) else 0)
    A = n - 2**log2(n)
    L = log2(n)
    assert L - b1(n) >= 0
    km1 = max(k-1,0)
    return (wt(A)+2)*Pf(f-1, A, km1)*(L - b1(n) + 1) + Pf(f-1, b2(A), k)

@lru_cache(maxsize=None)
def P(n, k):
    if n == 0 or k == 1:
        return (1 if (n==0 and k<3) else 0) + (1 if (k==1 and n>0) else 0)
    A = n - 2**log2(n)
    L = log2(n)
    km1 = max(k-1,0)
    bA = b2(A)
    assert A < n and bA < n, (n, A, bA)
    return (wt(A)+2)*P(A, km1)*(L - b1(n) + 1) + P(bA, k)

def T(n, k):
    return P(n, max(wt(n)+3-k, 0))

def padic2(n):
    if n == 0: return 0
    return (n & -n).bit_length()-1

def af(f, n):
    if f == 0: return 0
    if n == 0: return 1
    if n % 2 == 1: return af(f-1, n//2)
    return af(f-1, n//2) + af(f-1, max(n//2 - 2**padic2(n//2), 0))

@lru_cache(maxsize=None)
def A347205(n):
    if n == 0: return 1
    if n % 2 == 1: return A347205(n//2)
    h = n//2
    sub = h - 2**padic2(h)
    assert sub >= 0
    return A347205(h) + A347205(sub)

def A052852_list(N):
    a = [0, 1]
    for n in range(0, N):
        a.append((2*n+4)*a[n+1] - (n*n+2*n)*a[n])
    return a
