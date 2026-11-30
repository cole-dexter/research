import sys, math, time
import numpy as np
sys.path.insert(0,'.')
from ctiler import ctile2
N=int(sys.argv[1]); sA=int(sys.argv[2]); LIM=float(sys.argv[3]); LIM2=float(sys.argv[4])
T=N*(N+1)*(N+2)//3; sB=math.isqrt(T-sA*sA)
M=N-1
ar=np.array([k*(k+1) for k in range(1,M+1)],dtype=np.int64)
sums=np.zeros(1<<M,dtype=np.int64)
for i in range(M): sums[1<<i:1<<(i+1)]=sums[0:1<<i]+ar[i]
need=sA*sA-N*(N+1)
for m in np.nonzero(sums==need)[0]:
    m=int(m); X=[i+1 for i in range(M) if m>>i&1]+[N]; Y=[k for k in range(1,N) if k not in X]
    if sA<N+2 or (Y and sB<max(Y)+2): continue
    rY=ctile2(Y,sB,LIM)
    if rY is False: continue
    if rY is None: rY=ctile2(Y,sB,LIM2)
    if not rY: print("Y",Y,sB,rY); continue
    rX=ctile2(X,sA,LIM2)
    print("X",X,sA,"->",rX if not rX else "TILED","| Y",Y,sB,"TILED"); sys.stdout.flush()
    if rX: print("FOUND",X,sA,rX,Y,sB,rY); break
