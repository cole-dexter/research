import sys
from itertools import permutations
sys.setrecursionlimit(10000)
def canon(e):
    n=len(e)
    # find cycle vertices
    oncyc=[False]*n
    for v in range(n):
        seen={}
        x=v
        while x not in seen:
            seen[x]=1; x=e[x]
        # x on cycle
        y=x
        while True:
            oncyc[y]=True; y=e[y]
            if y==x: break
    ch=[[] for _ in range(n)]
    for v in range(n):
        if not oncyc[v]: ch[e[v]].append(v)
    memo={}
    def tstr(v):
        if v in memo: return memo[v]
        s='('+''.join(sorted(tstr(c) for c in ch[v]))+')'
        memo[v]=s; return s
    done=[False]*n; cycs=[]
    for v in range(n):
        if oncyc[v] and not done[v]:
            cyc=[]; y=v
            while True:
                cyc.append(y); done[y]=True; y=e[y]
                if y==v: break
            ss=[tstr(y) for y in cyc]
            L=len(ss)
            best=min(tuple(ss[i:]+ss[:i]) for i in range(L))
            cycs.append('['+''.join(best)+']')
    return '|'.join(sorted(cycs))
def partitions_ge2(n, maxp=None):
    if maxp is None: maxp=n
    if n==0: yield []; return
    for p in range(min(n,maxp),1,-1):
        for rest in partitions_ge2(n-p,p): yield [p]+rest
def perm_from_parts(parts):
    e=[];base=0
    for p in parts:
        for i in range(p): e.append(base+(i+1)%p)
        base+=p
    return e
def classes(N):
    res={2:{canon([1,0]):[1,0]}}
    for n in range(3,N+1):
        d={}
        for e in res[n-1].values():
            for w in range(n-1):
                f=list(e)+[w]
                c=canon(f)
                if c not in d: d[c]=f
        for parts in partitions_ge2(n):
            f=perm_from_parts(parts); c=canon(f)
            if c not in d: d[c]=f
        res[n]=d
    return res
if __name__=='__main__':
    N=int(sys.argv[1])
    res=classes(N)
    for n in range(2,N+1):
        print(n,len(res[n]),file=sys.stderr)
        with open(f'/tmp/claude-0/wf/scratch/a359628/classes{n}.txt','w') as fh:
            for e in res[n].values(): fh.write(' '.join(map(str,e))+'\n')
