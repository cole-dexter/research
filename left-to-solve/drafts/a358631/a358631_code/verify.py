from defs import *
from math import comb, factorial
a = A347205
def Q(n, x):
    w = wt(n)
    return sum(x**e * P(n, w+2-e) for e in range(w+2))
# 0. Q matches Lean sum form
for n in range(300):
    for x in [-1,0,1,2,3,7]:
        assert Q(n,x) == sum(x**(i-1)*T(n,i) for i in range(1, wt(n)+3))
# 1. Q recursion
for n in range(1, 3000):
    L = log2(n); A = n - 2**L
    c = (wt(A)+2)*(L - b1(n) + 1)
    allones = (A & (A+1)) == 0
    for x in [-1, 2, 5, -3]:
        if allones:
            assert b2(A) == A
            assert Q(n,x) == (c + x)*Q(A,x), (n,x)
        else:
            assert wt(b2(A)) == wt(A)+1
            assert Q(n,x) == c*Q(A,x) + Q(b2(A),x), (n,x)
print('Q recursion ok')
# P vanishing
for n in range(500):
    for k in range(wt(n)+3, wt(n)+8):
        assert P(n,k)==0
    assert P(n,1)==1
print('P vanishing ok')
# 2. b2 decomposition
for l in range(0, 9):
    for z in range(0, l):
        for y in range(2**z):
            A = 2**(l+1) - 2**(z+1) + y
            assert log2(A) == l and b2(A) == A + 2**z and b1(3*2**l - A - 1) == z+1
    A = 2**(l+1)-1
    assert b2(A) == A
print('b2 ok')
# 3. closed form binomial
for n in range(0,8):
    for m in range(0,8):
        assert a(2**m*(2**n-1)) == comb(n+m, n)
# Lemma B
for j in range(0,6):
    for z in range(0,8):
        for y in range(2**z):
            assert a(2**(z+1)*(2**(j+1)-1)+y) == a(2**(z+1)*(2**j-1)+y) + a(2**z*(2**(j+1)-1)+y)
# Lemma A iterated
for l in range(0,8):
    for x in range(2**l):
        for g in range(0,5):
            assert a(2**(l+g)+x) == a(2**l+x) + g*a(x)
print('Lemma A,B ok')
# 4. odd-part sum
for k in range(0, 300):
    for j in range(0, 7):
        assert a(2**j*(2*k+1)) == sum(a(2**i*k) for i in range(j+1))
print('odd part ok')
# 5. H closed form
def C(n,k): return comb(n,k) if 0<=k<=n else 0
for n in range(0, 11):
    for j in range(0, 6):
        H = {}
        for k in range(2**n):
            H[wt(k)] = H.get(wt(k),0) + a(2**j*k)
        for w in range(0, n+2):
            val = H.get(w,0)
            if w == 0: assert val == 1
            else: assert val == C(n,w)*C(n+j,w) - C(n,w+1)*C(n+j,w-1), (n,j,w,val)
print('H closed ok')
# 6
for n in range(0, 30):
    for w in range(0, n+2):
        H0 = 1 if w==0 else C(n,w)**2 - C(n,w+1)*C(n,w-1)
        H1 = 1 if w==0 else C(n,w)*C(n+1,w) - C(n,w+1)*C(n+1,w-1)
        assert (w+1)*(H0+H1) == 2*C(n,w)*C(n+2,w), (n,w)
print('identity d ok')
# 7
def rho(p,n): return sum(factorial(w)*C(p,w)*C(n,w) for w in range(0, min(p,n)+1))
for p in range(0,15):
    for n in range(1,15):
        assert rho(p+1,n) == rho(p,n) + n*rho(p,n-1)
        assert rho(p, n) == rho(p, n-1) + p*rho(p-1,n-1) if p>=1 else True
bl = A052852_list(30)
for n in range(0, 25):
    assert rho(n+2,n) == bl[n+1]
print('rho ok')
