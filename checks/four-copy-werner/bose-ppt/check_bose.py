"""Exact, standard-library check of a negative fully PPT two-Bose extension.

The certificate is the integer array in bose-ppt2.json.  This program uses
only finite integer matrix operations for positive semidefiniteness. There is
no numerical tolerance and no optimization package is needed.
"""
from fractions import Fraction
from functools import reduce
from itertools import permutations, product, combinations_with_replacement
from math import gcd, prod
from pathlib import Path
import json
P=list(permutations(range(3)))
def arr(n):return [[0]*n for _ in range(n)]
def mv(A,v):return [sum(a*w for a,w in zip(row,v)) for row in A]
def mm(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def flat(A):return tuple(x for row in A for x in row)
def rank(A):
    a=[list(map(Fraction,row)) for row in A]; pos=0
    for j in range(len(a[0])):
        p=next((i for i in range(pos,len(a)) if a[i][j]),None)
        if p is None:continue
        a[pos],a[p]=a[p],a[pos]; d=a[pos][j]
        for i in range(pos+1,len(a)):
            q=a[i][j]/d
            if q:a[i]=[x-q*y for x,y in zip(a[i],a[pos])]
        pos+=1
        if pos==len(a):break
    return pos
def matrix_units(d,pt):
    words=list(product(range(d),repeat=3)); ids={v:i for i,v in enumerate(words)}
    out=[]
    for p in P:
        M=arr(len(words))
        for row in words:
            col=tuple(row[p.index(i)] for i in range(3));r=list(row);c=list(col)
            if pt is not None:r[pt],c[pt]=c[pt],r[pt]
            M[ids[tuple(r)]][ids[tuple(c)]]=1
        out.append(M)
    return out
def reps(d,pt,B):
    words=list(product(range(d),repeat=3))
    def vec(wgts):return [wgts.get(w,0) for w in words]
    if pt is None:
        V=[[vec({(0,0,0):1})],
           [vec({(0,0,1):1,(0,1,0):-1}),vec({(0,1,0):1,(1,0,0):-1})]]
        if d>=3:
            V.append([vec({p:(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3)) for p in P})])
    else:
        i,j=[a for a in range(3) if a!=pt];e=[1,1,1];e[pt]=0
        V=[[vec({tuple(e):1})]]
        if d>=3:
            f=e.copy();g=e.copy();f[i]=2;g[j]=2
            V.append([vec({tuple(f):1,tuple(g):-1})])
        V.append([vec({w:1 for w in words if w[pt]==w[a] and w[b]==0}) for a,b in [(i,j),(j,i)]])
    compressed=[]
    for v in V:
        for M in B:
            images=[mv(M,w) for w in v]
            assert rank(v+images)==len(v) # checked invariant subspace
        compressed.append([mm(mm(v,M),list(zip(*v))) for M in B])
    # The local six diagrams span a *-algebra; d=2 has exactly one relation.
    span={flat(M):p for p,M in enumerate(B)}
    tiled=set()
    for M in B:
        tiled.add(flat(M));tiled.add(tuple(d*x for x in flat(M)))
    for M,N in product(B,repeat=2):assert flat(mm(M,N)) in tiled
    assert all(flat(list(zip(*M))) in span for M in B)
    assert rank([flat(M) for M in B])==rank([sum((flat(T[i]) for T in compressed),()) for i in range(6)])
    return compressed
def psd(M):
    A=M;rank_count=0
    while A:
        assert all(A[i][j]==A[j][i] for i in range(len(A)) for j in range(len(A)))
        if any(A[i][i]<0 for i in range(len(A))):return False,0
        p=next((i for i in range(len(A)) if A[i][i]),None)
        if p is None:return all(not x for x in flat(A)),rank_count
        d=A[p][p]; J=[j for j in range(len(A)) if j!=p]
        A=[[d*A[i][j]-A[i][p]*A[p][j] for j in J] for i in J]
        g=reduce(gcd,flat(A),0)
        if g>1:A=[[x//g for x in row] for row in A]
        rank_count+=1
    return True,rank_count
def key(t):
    c=lambda p: P.index(tuple(p))
    swap=P[1]  # swap slots B1 and B2
    lhs=lambda i:c([P[i][swap[j]] for j in range(3)])
    rhs=lambda i:c([swap[P[i][j]] for j in range(3)])
    inv=lambda i:c([P[i].index(j) for j in range(3)])
    def sort(k):return (k[0],)+tuple(sorted(k[1:]))
    seen={sort(t)}; todo=list(seen)
    while todo:
        v=todo.pop()
        for g in (lhs,rhs,inv):
            k=sort(tuple(map(g,v)))
            if k not in seen:seen.add(k);todo.append(k)
    return ''.join(map(str,min(seen)))
def local_score(d,M,ancilla):
    words=list(product(range(d),repeat=3)); s=0
    for i,(a,b,c) in enumerate(words):
        for j,(x,y,z) in enumerate(words):
            if c==z:
                om=(a==b and x==y)
                s+=M[i][j]*(om if ancilla else 2*((a,b)==(x,y))-int(om))
    return s
def check():
    data=json.loads(Path(__file__).with_name('bose-ppt2.json').read_text())
    coeffs={t:data.get(key(t),0) for t in product(range(6),repeat=3)}
    for pt in (None,0,2):
        B={d:matrix_units(d,pt) for d in (2,3)}
        T={d:reps(d,pt,B[d]) for d in (2,3)}
        stats=[]
        for A in T[2]:
            for U,V in combinations_with_replacement(T[3],2):
                ix=list(product(range(len(A[0])),range(len(U[0])),range(len(V[0]))))
                M=arr(len(ix))
                for m,(a,b,c) in enumerate(ix):
                    for n,(i,j,k) in enumerate(ix):
                        M[m][n]=sum(q*A[s][a][i]*U[t][b][j]*V[u][c][k] for (s,t,u),q in coeffs.items())
                ok,r=psd(M);assert ok,(pt,m,r)
                stats.append((len(ix),r))
        print('partial transpose of stored variable',pt,'exact PSD blocks',len(stats),'ranks',stats)
        if pt==0:
            E={(d,i):local_score(d,M,d==2) for d in (2,3) for i,M in enumerate(B[d])}
            trace={(d,i):sum(M[j][j] for j in range(len(M))) for d in (2,3) for i,M in enumerate(B[d])}
            val=lambda a:sum(q*a[2,s]*a[3,t]*a[3,u] for (s,t,u),q in coeffs.items())
            num,den=val(E),val(trace)
            assert num<0 and den>0
            print('exact trace',den,'objective numerator',num,'normalized',Fraction(num,den))
if __name__=='__main__':check()
