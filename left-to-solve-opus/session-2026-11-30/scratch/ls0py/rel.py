import itertools, sys
import numpy as np
exec(open('/tmp/claude-0/wf/scratch/ls0py/petersen.py').read().split("for n in range(2,6):")[0])
def canon_mult(n,mult):  # mult dict pair->count
    best=None
    for p in itertools.permutations(range(n)):
        t=tuple(sorted((tuple(sorted((p[a],p[b]))),c) for (a,b),c in mult.items() if c>0))
        if best is None or t<best: best=t
    return best
def achievable(n):
    S=set()
    for lab in partitions(n):
        parts=[[v for v in range(10) if lab[v]==c] for c in range(n)]
        if all(is_tree(P) for P in parts):
            mult={}
            for a,b in E:
                if lab[a]!=lab[b]:
                    k=tuple(sorted((lab[a],lab[b]))); mult[k]=mult.get(k,0)+1
            S.add(canon_mult(n,mult))
    return S
def connected_subsets(n,pairs):
    res=[]
    for mask in range(1<<len(pairs)):
        par=list(range(n))
        def f(x):
            while par[x]!=x: par[x]=par[par[x]]; x=par[x]
            return x
        for i,(a,b) in enumerate(pairs):
            if mask>>i&1: par[f(a)]=f(b)
        if len({f(v) for v in range(n)})==1: res.append(mask)
    return res
def run(n,ps):
    m=n+5
    pairs=list(itertools.combinations(range(n),2))
    P=len(pairs)
    cs=connected_subsets(n,pairs)
    csm=np.array([[mask>>i&1 for i in range(P)] for mask in cs],dtype=bool)
    ach=achievable(n)
    vecs=[]
    def rec(i,rem,cur):
        if i==P-1: vecs.append(cur+[rem]); return
        for c in range(rem+1): rec(i+1,rem-c,cur+[c])
    rec(0,m,[])
    V=np.array(vecs)
    print(n,"multigraphs",len(V),"achievable classes",len(ach))
    for p in ps:
        q=1-p
        Q=q**V  # prob pair absent
        # R = sum over connected masks prod_{in}(1-Q) prod_{out} Q
        R=np.zeros(len(V))
        for row in csm:
            R+=np.prod(np.where(row,1-Q,Q),axis=1)
        mx=R.max()
        opt=[V[i] for i in np.where(R>mx-1e-12)[0]]
        classes={canon_mult(n,{pairs[j]:int(v[j]) for j in range(P)}) for v in opt}
        ok=all(c in ach for c in classes)
        print(" p",p,"max",round(mx,10),"opt classes",len(classes),"all achievable" if ok else "NOT ACHIEVABLE", [c for c in classes][:2])
        sys.stdout.flush()
for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
    run(n,[0.01,0.1,0.3,0.5,0.7,0.9,0.99])
