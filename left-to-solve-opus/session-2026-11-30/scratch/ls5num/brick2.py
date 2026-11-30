from math import gcd, isqrt
from sympy import factorint
LIM=80
pairs=[(a,b,a*a-b*b,2*a*b,a*a+b*b) for a in range(2,LIM) for b in range(1,a) if (a-b)%2==1 and gcd(a,b)==1]
n=0; mism=0; minexp1=[]
for (a,b,u1,v1,w1) in pairs:
    for (m,nn,u2,v2,w2) in pairs:
        s=(v1*u2)**2+(u1*v2)**2; q=isqrt(s)
        if q*q!=s: continue
        n+=1
        D=(w1*u2)**2+(u1*v2)**2
        f=factorint(D)
        canon=[a,b,m,nn,a+b,a-b,m+nn,m-nn,w1,u1,w2,u2,a*b,m*nn,v1,v2,w1*u2,u1*v2,w1*v2,v1*u2,u1*u2,v1*v2,w1*w2]
        e1=[p for p,e in f.items() if e==1]
        good=[p for p in e1 if all(gcd(p,z)==1 for z in canon)]
        if e1!=good: mism+=1
        minexp1.append(len(e1))
print(n,"mismatch",mism,"min #exp1 primes",min(minexp1))
