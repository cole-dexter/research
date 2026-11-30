import random
from fractions import Fraction as Fr
import sympy
def detL(e,W,n):
    W=sorted(W); m=len(W)
    if m==0: return 1
    M=sympy.Matrix(m,m,lambda i,j: (n-2) if i==j else (-1 if (W[j]!=e[W[i]]) else 0))
    return M.det()
def formula(e,W,n):
    a=n-1; Ws=set(W); m=len(W); c=n-m
    # e-cycles inside W
    prod=Fr(1); seen=set()
    for u in W:
        # detect cycle containing u inside W
        x=u; path=[]
        ok=True
        for _ in range(n+1):
            if x not in Ws: ok=False;break
            x=e[x]
        if ok:
            # u's orbit stays in W forever; find cycle
            y=u
            for _ in range(n): y=e[y]
            cyc=[y]; z=e[y]
            while z!=y: cyc.append(z); z=e[z]
            key=frozenset(cyc)
            if key not in seen:
                seen.add(key); prod*= (1-Fr(-1,a)**len(cyc))
    s=Fr(c)
    for u in W:
        d=0; x=e[u]
        while x in Ws and d<=n: d+=1; x=e[x]
        if d>n: continue
        s+=Fr(-1,a)**(d+1)
    return Fr(a)**m/n*prod*s
random.seed(1)
bad=0
for t in range(300):
    n=random.randint(3,8)
    e=[random.choice([w for w in range(n) if w!=v]) for v in range(n)]
    k=random.randint(2,n)
    W=random.sample(range(n),n-k)
    if detL(e,W,n)!=formula(e,W,n): bad+=1; print(e,W,detL(e,W,n),formula(e,W,n))
print('mismatches',bad)
