import itertools, math, sys
from fractions import Fraction as Fr
from functools import reduce
def partitions(n, maxp=None):
    if maxp is None: maxp=n
    if n==0: yield (); return
    for p in range(min(n,maxp),0,-1):
        for r in partitions(n-p,p): yield (p,)+r
def ctype(p):
    n=len(p); seen=[False]*n; t=[]
    for i in range(n):
        if not seen[i]:
            l=0; j=i
            while not seen[j]: seen[j]=True; j=p[j]; l+=1
            t.append(l)
    return tuple(sorted(t,reverse=True))
def lcm(l): return reduce(lambda a,b:a*b//math.gcd(a,b), l, 1)
def rep(part):
    p=[];s=0
    for l in part:
        p+= [s+(i+1)%l for i in range(l)]; s+=l
    return tuple(p)
def compose(p,q): # (p*q)(i) = p(q(i))  (Equiv.Perm mul: (f*g) x = f (g x))
    return tuple(p[q[i]] for i in range(len(p)))
def inverse(p):
    r=[0]*len(p)
    for i,v in enumerate(p): r[v]=i
    return tuple(r)
def transitive(gens,n):
    seen={0}; st=[0]
    while st:
        u=st.pop()
        for g in gens:
            for v in (g[u], inverse(g)[u]):
                if v not in seen: seen.add(v); st.append(v)
    return len(seen)==n
for d in range(2,int(sys.argv[1])+1):
    perms=list(itertools.permutations(range(d)))
    byclass={}
    for p in perms: byclass.setdefault(ctype(p),[]).append(p)
    branch=[l for l in partitions(d) if any(x>1 for x in l) and reduce(math.gcd,l)==1]
    v=lambda l: d-len(l)
    bad=[]; tot=0
    for a,b,c in itertools.combinations_with_replacement(branch,3):
        S=v(a)+v(b)+v(c)
        if S%2 or S < 2*(d-1): continue
        if sum(1-Fr(1,lcm(l)) for l in (a,b,c))==2: continue
        tot+=1
        x=rep(a); ok=False
        for y in byclass[b]:
            z=inverse(compose(x,y))
            if ctype(z)==c and transitive([x,y,z],d): ok=True;break
        if not ok: bad.append((a,b,c))
    print(d,'data',tot,'nonrealizable',bad,flush=True)
