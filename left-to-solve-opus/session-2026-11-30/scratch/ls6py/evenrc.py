from sympy import symbols, Poly, expand
import sys
# counts via polynomial in x: rows even: (E_l(x))^k where E_l = sum_{j even} C(l,j) x^j
from math import comb
def polypow(p, k):
    r=[1]
    for _ in range(k):
        q=[0]*(len(r)+len(p)-1)
        for i,a in enumerate(r):
            if a==0: continue
            for j,b in enumerate(p):
                q[i+j]+=a*b
        r=q
    return r
bad=[]
for l in range(1,13):
    for k in range(l,16):
        El=[comb(l,j) if j%2==0 else 0 for j in range(l+1)]
        Ek=[comb(k,j) if j%2==0 else 0 for j in range(k+1)]
        A=polypow(El,k); B=polypow(Ek,l)
        N=k*l
        for i in range(N+1):
            if i+1 <= k*(l//2):
                a=A[i] if i<len(A) else 0; b=B[i] if i<len(B) else 0
                if a>b: bad.append((k,l,i,a,b))
print(len(bad)); print(bad[:20])
