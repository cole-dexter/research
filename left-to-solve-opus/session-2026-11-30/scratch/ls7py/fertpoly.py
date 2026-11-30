import itertools, sys, numpy as np
from collections import defaultdict
def ssort(w):
    if not w: return []
    m=max(w); i=w.index(m)
    return ssort(w[:i])+ssort(w[i+1:])+[m]
def des(w): return sum(1 for i in range(len(w)-1) if w[i]>w[i+1])
import sympy
x=sympy.symbols('x')
for n in range(1,int(sys.argv[1])+1):
    polys=defaultdict(lambda: defaultdict(int))
    for p in itertools.permutations(range(n)):
        w=list(p); s=tuple(ssort(w))
        polys[s][des(w)+1]+=1
    bad=0; checked=0
    seen=set()
    for s,coef in polys.items():
        key=tuple(sorted(coef.items()))
        if key in seen: continue
        seen.add(key); checked+=1
        P=sum(c*x**k for k,c in coef.items())
        P=sympy.Poly(P,x)
        # real-rootedness: number of real roots (with multiplicity) == degree
        nreal=sum(mult for r,mult in sympy.roots(P, filter=None).items()) if False else None
        Q=sympy.Poly(sympy.sqf_part(P.as_expr()),x)
        cnt=sympy.polys.polytools.count_roots(Q)
        if cnt!=Q.degree():
            bad+=1
            if bad<=3: print('NON-REAL-ROOTED', n, s, dict(coef))
    print(n,'images',len(polys),'distinct polys',checked,'bad',bad, flush=True)
