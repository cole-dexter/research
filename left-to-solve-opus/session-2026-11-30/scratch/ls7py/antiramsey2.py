import itertools, sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def forest_edges(k,t,removed):
    # vertices: P4 i: (4i..4i+3), K2 j: 4k+2j, 4k+2j+1 ; edges as vertex index pairs
    E=[]
    for i in range(k):
        b=4*i
        E.append((b,b+1)); 
        if i not in removed: E.append((b+1,b+2))
        E.append((b+2,b+3))
    for j in range(t):
        b=4*k+2*j; E.append((b,b+1))
    return E, 4*k+2*t
def copies(n,FE,nv):
    S=set()
    for f in itertools.permutations(range(n),nv):
        S.add(frozenset(frozenset((f[a],f[b])) for a,b in FE))
    return S
def feasible(n,cps,m):
    edges=[frozenset(p) for p in itertools.combinations(range(n),2)]
    eid={e:i for i,e in enumerate(edges)}
    top=[0]
    def nv(): top[0]+=1; return top[0]
    x=[[nv() for c in range(m)] for e in edges]
    cl=[]
    for e in range(len(edges)):
        cl.append(x[e])
        for c1,c2 in itertools.combinations(range(m),2): cl.append([-x[e][c1],-x[e][c2]])
    for c in range(m): cl.append([x[e][c] for e in range(len(edges))])
    # symmetry breaking (value precedence): edge e may use color c>=1 only if some earlier edge uses c-1
    cl.append([x[0][0]])
    for e in range(1,len(edges)):
        for c in range(1,m):
            cl.append([-x[e][c]]+[x[e2][c-1] for e2 in range(e)])
    eq={}
    def geteq(a,b):
        key=(min(a,b),max(a,b))
        if key in eq: return eq[key]
        v=nv(); eq[key]=v
        ys=[]
        for c in range(m):
            y=nv(); ys.append(y)
            cl.append([-y,x[a][c]]); cl.append([-y,x[b][c]])
        cl.append([-v]+ys)
        return v
    for cp in cps:
        es=[eid[e] for e in cp]
        cl.append([geteq(a,b) for a,b in itertools.combinations(es,2)])
    s=Cadical153(bootstrap_with=cl); r=s.solve(); s.delete(); return r
def ar(n,k,t,removed,start=1):
    FE,nvx=forest_edges(k,t,removed)
    cps=copies(n,FE,nvx)
    lo=start
    assert feasible(n,cps,lo)
    while feasible(n,cps,lo+1): lo+=1
    return lo
for (k,t,n) in [tuple(map(int,a.split(','))) for a in sys.argv[1:]]:
    a2=ar(n,k,t,set(range(k))); a1=ar(n,k,t,set(),a2)
    print('k',k,'t',t,'n',n,'ar(F)=',a1,'ar(F-S)=',a2, 'DIFF' if a1!=a2 else '', flush=True)
