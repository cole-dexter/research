# Exact mixed volume by integer lifting: a cell = one edge from each support whose lower inner normal is supported there.
# Exact rational arithmetic; a lifting with any tie is rejected.  MV = sum |det|.
import itertools,random,sys
from fractions import Fraction as F
def inv(M):
    n=len(M);A=[[F(x) for x in r]+[F(int(i==j)) for j in range(n)] for i,r in enumerate(M)];d=F(1)
    for c in range(n):
        p=next((r for r in range(c,n) if A[r][c]!=0),None)
        if p is None:return 0,None
        if p!=c:A[c],A[p]=A[p],A[c];d=-d
        v=A[c][c];d*=v;A[c]=[x/v for x in A[c]]
        for r in range(n):
            if r!=c and A[r][c]!=0:
                f=A[r][c];A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    return d,[r[n:] for r in A]
def mv(S,seed):
    n=len(S);rng=random.Random(seed);W=[[rng.randrange(1,10**6) for _ in s] for s in S];tot=0;cells=0
    E=[list(itertools.combinations(range(len(s)),2)) for s in S];cache={}
    for ch in itertools.product(*E):
        M=[[a-b for a,b in zip(S[i][e[0]],S[i][e[1]])] for i,e in enumerate(ch)]
        key=str(M)
        if key not in cache: cache[key]=inv(M)
        d,I=cache[key]
        if d==0:continue
        rhs=[W[i][e[1]]-W[i][e[0]] for i,e in enumerate(ch)]
        v=[sum(I[r][k]*rhs[k] for k in range(n)) for r in range(n)]
        ok=True;tie=False
        for i,e in enumerate(ch):
            h=lambda k:W[i][k]+sum(a*b for a,b in zip(S[i][k],v))
            h0=h(e[0])
            for k in range(len(S[i])):
                if k in e:continue
                x=h(k)
                if x<h0:ok=False;break
                if x==h0:tie=True
            if not ok:break
        if ok:
            if tie:return 'tie'
            tot+=abs(d);cells+=1
    return tot,cells
def sup(K,corner):
    """variables u1..uK,v1..vK. corner: three-term recurrence; else eq (1) directly"""
    N=2*K;e=lambda i,s=1:tuple(s if j==i else 0 for j in range(N));o=tuple([0]*N);S=[]
    for c in (0,1):
        U=lambda k:e(k+K*c);V=lambda k:e(k+K*(1-c),-1)
        if corner:
            for k in range(K): S.append([o,U(k),V(k)]+([U(k-1)] if k>0 else [])+([U(k+1)] if k<K-1 else []))
        else:
            for k in range(1,K): S.append([o,U(k),U(0)]+[V(j) for j in range(k)])
            S.append([o,U(0)]+[V(j) for j in range(K)])
    return S
for K,c in ((1,1),(2,1),(2,0),(3,1)):
    print('K',K,'corner' if c else 'eq1',[mv(sup(K,c),s) for s in ((1,2,3) if K<3 else (1,2))],flush=True)
