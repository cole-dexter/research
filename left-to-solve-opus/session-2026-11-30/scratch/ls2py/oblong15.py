import sys, math, itertools
sys.path.insert(0,'/tmp/claude-0/wf/scratch/ls2py')
from oblong import tile
N=15; T=N*(N+1)*(N+2)//3
ar={k:k*(k+1) for k in range(1,N+1)}
good=[]
for r in range(1,N):
    for S in itertools.combinations(range(1,N),r):
        S=list(S)+[N]
        A=sum(ar[k] for k in S); B=T-A
        sA=math.isqrt(A); sB=math.isqrt(B)
        if sA*sA==A and sB*sB==B and B>0:
            C=[k for k in range(1,N) if k not in S]
            if sA>=N+2 and sB>=max(C)+2: good.append((S,sA,C,sB))
print(len(good))
cache={}
def t(S,s,lim):
    key=(tuple(S),s)
    if key in cache and cache[key] is not None: return cache[key]
    r=tile(S,s,limit=lim); cache[key]=r; return r
res=[]
for S,sA,C,sB in good:
    r1=t(C,sB,3e6)
    if r1 is False: continue
    r2=t(S,sA,3e6)
    print(S,sA,"->",r2 if r2 in (None,False) else "TILED", "|", C,sB,"->",r1 if r1 in (None,False) else "TILED"); sys.stdout.flush()
    if r1 and r2: print("FOUND",S,sA,r2,C,sB,r1); break
