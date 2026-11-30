import random, itertools, sys
from fractions import Fraction
def gamma_ok(n,arcs,k,d):
    bound=Fraction(k)+Fraction(d-k,d+1)
    for r in range(2,n+1):
        for S in itertools.combinations(range(n),r):
            Ss=set(S)
            c=sum(1 for a,b in arcs if a in Ss and b in Ss)
            if c> bound*(r-1): return False
    return True
def decomposable(n,arcs,k,d):
    m=len(arcs)
    # assign colors 0..k; class k (last) has outdeg<=d; each class: indeg<=1, acyclic
    indeg=[[0]*n for _ in range(k+1)]
    outl=[0]*n
    par=[[None]*n for _ in range(k+1)]  # parent pointer: unique in-arc source
    def creates_cycle(c,a,b):
        # adding a->b with b having no parent in class c: cycle iff a is descendant of b, i.e., following parents from a reaches b
        x=a
        while x is not None:
            if x==b: return True
            x=par[c][x]
        return False
    order=sorted(range(m),key=lambda i:arcs[i][1])
    def rec(j):
        if j==m: return True
        a,b=arcs[order[j]]
        for c in range(k+1):
            if indeg[c][b]>=1: continue
            if c==k and outl[a]>=d: continue
            if creates_cycle(c,a,b): continue
            indeg[c][b]=1; par[c][b]=a
            if c==k: outl[a]+=1
            if rec(j+1): return True
            indeg[c][b]=0; par[c][b]=None
            if c==k: outl[a]-=1
        return False
    return rec(0)
rng=random.Random(int(sys.argv[1]))
tested=0
for trial in range(400000):
    n=rng.randint(4,8); k=1; d=rng.choice([2,3,4,5])
    # random digraph with in-degree <= k+1
    arcs=set()
    p=rng.random()*0.7+0.2
    for b in range(n):
        srcs=[a for a in range(n) if a!=b]
        rng.shuffle(srcs)
        for a in srcs[:k+1]:
            if rng.random()<p: arcs.add((a,b))
    arcs=list(arcs)
    if not gamma_ok(n,arcs,k,d): continue
    tested+=1
    if not decomposable(n,arcs,k,d):
        print("COUNTEREX",n,k,d,arcs); sys.stdout.flush(); break
print("tested",tested)
