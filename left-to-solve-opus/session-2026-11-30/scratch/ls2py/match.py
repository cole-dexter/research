import itertools, numpy as np, sys
from collections import Counter
def matchings(m):
    pts=list(range(m))
    def rec(rem):
        if not rem: yield []; return
        a=rem[0]
        for i in range(1,len(rem)):
            b=rem[i]
            for r in rec(rem[1:i]+rem[i+1:]): yield [(a,b)]+r
    out=[]
    for M in rec(pts):
        p=[0]*m
        for a,b in M: p[a]=b; p[b]=a
        out.append(tuple(p))
    return out
def cosettype(p,q):
    m=len(p); seen=[False]*m; parts=[]
    for s in range(m):
        if seen[s]: continue
        # cycle of p∪q alternating
        x=s; L=0
        while True:
            seen[x]=True; y=p[x]; seen[y]=True; L+=1
            x=q[y]
            if x==s: break
        parts.append(L)
    return tuple(sorted(parts,reverse=True))
def partitions(n,maxp=None):
    if maxp is None: maxp=n
    if n==0: yield (); return
    for k in range(min(n,maxp),0,-1):
        for r in partitions(n-k,k): yield (k,)+r
for n in range(2,6):
    Ms=matchings(2*n); N=len(Ms)
    T=[[cosettype(Ms[i],Ms[j]) for j in range(N)] for i in range(N)]
    for mu in partitions(n):
        c1=mu.count(1)
        if not (c1>=2 or (n!=4 and mu==(n-1,1))): continue
        A=np.array([[1.0 if T[i][j]==mu else 0.0 for j in range(N)] for i in range(N)])
        # check Related definition: sigma=p*q cycle type + fixed points = mu+mu. coset type mu <-> sigma cycle type mu+mu (each coset part k gives two k-cycles). ok
        ev=np.linalg.eigvalsh(A)
        # eigenvalues on 1-perp: A is regular so all-ones is eigenvector with degree
        deg=A.sum(1)[0]
        evs=sorted(ev)
        # remove one copy of deg
        lst=list(evs); 
        k=min(range(len(lst)),key=lambda i:abs(lst[i]-deg)); lst.pop(k)
        lam2=max(lst)
        # tau values: u=0,v=1
        taus=set()
        def Nrel(p,u,v):
            i=Ms.index(p)
            return sum(1 for j in range(N) if A[i][j]==1 and Ms[j][u]==v)
        ps=[p for p in Ms if p[0]==1]; qs=[q for q in Ms if q[0]!=1]
        for p in ps[:3]:
            for q in qs[:6]:
                taus.add(Nrel(p,0,1)-Nrel(q,0,1))
        print(n,mu,"deg",deg,"lam2",round(lam2,6),"taus",sorted(taus), "OK" if lam2<=min(taus)+1e-9 else "VIOLATION")
    sys.stdout.flush()
