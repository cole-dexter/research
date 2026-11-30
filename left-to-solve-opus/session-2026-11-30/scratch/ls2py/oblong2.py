import sys, math, itertools, time
sys.path.insert(0,'/tmp/claude-0/wf/scratch/ls2py')
from oblong import tile
# count 2-part splits of {1..N} with both areas square and feasible sizes
for N in range(5,23):
    T=N*(N+1)*(N+2)//3
    # areas a_k
    ar=[k*(k+1) for k in range(N+1)]
    # DP over subsets is 2^N; use meet: enumerate subsets containing N via recursion with area
    cands=[]
    others=list(range(1,N))
    # iterate subsets of others via bitmask (2^(N-1))
    if N>21: break
    sq=set(i*i for i in range(0,math.isqrt(T)+2))
    M=N-1
    # precompute subset sums by halves
    import numpy as np
    sums=np.zeros(1<<M,dtype=np.int64)
    for i in range(M):
        sums[1<<i:1<<(i+1)]=sums[0:1<<i]+ar[i+1]
    A=sums+ar[N]
    B=T-A
    rA=np.floor(np.sqrt(A.astype(np.float64))+0.5).astype(np.int64)
    rB=np.floor(np.sqrt(B.astype(np.float64))+0.5).astype(np.int64)
    ok=(rA*rA==A)&(rB*rB==B)&(B>0)
    idx=np.nonzero(ok)[0]
    good=[]
    for m in idx:
        S=[i+1 for i in range(M) if m>>i&1]+[N]
        C=[k for k in range(1,N) if k not in S]
        sA=int(rA[m]); sB=int(rB[m])
        if sA<N+2 or sB<max(C)+2: continue
        good.append((S,sA,C,sB))
    print("N",N,"T",T,"area-feasible 2-splits",len(good)); sys.stdout.flush()
    for S,sA,C,sB in good[:200]:
        r1=tile(C,sB,limit=2e5)
        if not r1: continue
        r2=tile(S,sA,limit=2e5)
        print("  try",S,sA,C,sB,"C:",bool(r1),"S:",r2 if r2 is None else bool(r2)); sys.stdout.flush()
        if r1 and r2:
            print("FOUND",N,S,sA,r2,C,sB,r1); sys.stdout.flush(); sys.exit(0)
