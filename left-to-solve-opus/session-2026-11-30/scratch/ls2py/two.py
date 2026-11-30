import sys, math, time
import numpy as np
sys.path.insert(0,'.')
from ctiler import ctile2
N=int(sys.argv[1]); sA=int(sys.argv[2]); LIM=float(sys.argv[3])
T=N*(N+1)*(N+2)//3; sB=math.isqrt(T-sA*sA); assert sA*sA+sB*sB==T
M=N-1  # part A contains N? enumerate subsets containing N for part with side sA, and also for side sB
ar=np.array([k*(k+1) for k in range(1,M+1)],dtype=np.int64)
sums=np.zeros(1<<M,dtype=np.int64)
for i in range(M): sums[1<<i:1<<(i+1)]=sums[0:1<<i]+ar[i]
cnt=0; t0=time.time(); unk=0
for sX,sY in ((sA,sB),(sB,sA)):
    need=sX*sX-N*(N+1)
    idx=np.nonzero(sums==need)[0]
    print("side for N-part",sX,"count",len(idx)); sys.stdout.flush()
    for m in idx:
        m=int(m)
        X=[i+1 for i in range(M) if m>>i&1]+[N]
        Y=[k for k in range(1,N) if k not in X]
        if sX<N+2 or (Y and sY<max(Y)+2): continue
        cnt+=1
        rY=ctile2(Y,sY,LIM)
        if not rY:
            if rY is None: unk+=1
            continue
        rX=ctile2(X,sX,LIM)
        if rX is None: unk+=1
        if rX:
            print("FOUND",N,"X",X,sX,rX,"Y",Y,sY,rY); sys.stdout.flush(); sys.exit(0)
        if cnt%500==0: print("cnt",cnt,"unk",unk,"%.0fs"%(time.time()-t0)); sys.stdout.flush()
print("none; cnt",cnt,"unk",unk)
