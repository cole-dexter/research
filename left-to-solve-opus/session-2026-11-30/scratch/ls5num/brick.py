import math, sys
from math import gcd, isqrt
from sympy import factorint
LIM = int(sys.argv[1]) if len(sys.argv)>1 else 120
pairs = []
for a in range(2, LIM):
    for b in range(1, a):
        if (a-b)%2==1 and gcd(a,b)==1:
            pairs.append((a,b,a*a-b*b,2*a*b,a*a+b*b))
print("pairs", len(pairs))
hits = 0
bad = []
for (a,b,u1,v1,w1) in pairs:
    for (m,n,u2,v2,w2) in pairs:
        s = (v1*u2)**2 + (u1*v2)**2
        q = isqrt(s)
        if q*q != s: continue
        hits += 1
        D = (w1*u2)**2 + (u1*v2)**2
        f = factorint(D)
        canon = [a,b,m,n,a+b,a-b,m+n,m-n,w1,u1,w2,u2,a*b,m*n,v1,v2,w1*u2,u1*v2,w1*v2,v1*u2,u1*u2,v1*v2,w1*w2]
        good = [p for p,e in f.items() if e==1 and all(gcd(p,z)==1 for z in canon)]
        if not good:
            bad.append((a,b,m,n,f))
            print("COUNTEREXAMPLE", a,b,m,n, f, flush=True)
print("hits", hits, "bad", len(bad))
