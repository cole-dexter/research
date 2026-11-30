import sys, math, time, random
import numpy as np
sys.path.insert(0,'.')
from ctiler import ctile2, lib2
N=int(sys.argv[1]); sA=int(sys.argv[2]); LIM=float(sys.argv[3]); LIM2=float(sys.argv[4]); K=int(sys.argv[5])
T=N*(N+1)*(N+2)//3; sB=math.isqrt(T-sA*sA)
M=N-1
ar=np.array([k*(k+1) for k in range(1,M+1)],dtype=np.int64)
sums=np.zeros(1<<M,dtype=np.int64)
for i in range(M): sums[1<<i:1<<(i+1)]=sums[0:1<<i]+ar[i]
stats={'Yfalse':0,'Yunk':0,'Ytile':0}
unkY=[]; tileY=[]
for sX,sY in ((sA,sB),(sB,sA)):
    need=sX*sX-N*(N+1)
    for m in np.nonzero(sums==need)[0]:
        m=int(m); X=[i+1 for i in range(M) if m>>i&1]+[N]; Y=[k for k in range(1,N) if k not in X]
        if sX<N+2 or (Y and sY<max(Y)+2): continue
        rY=ctile2(Y,sY,LIM)
        if rY is False: stats['Yfalse']+=1
        elif rY is None: stats['Yunk']+=1; unkY.append((X,sX,Y,sY))
        else: stats['Ytile']+=1; tileY.append((X,sX,Y,sY,rY))
print(stats); sys.stdout.flush()
# For tileable Y, test X with big limit
for X,sX,Y,sY,rY in tileY:
    t=time.time(); rX=ctile2(X,sX,LIM2)
    print("X",X,sX,"->",rX if not rX else "TILED","%.1fs"%(time.time()-t),"| Y",Y,sY); sys.stdout.flush()
    if rX: print("FOUND",X,sX,rX,Y,sY,rY); sys.exit(0)
random.seed(1); random.shuffle(unkY)
for X,sX,Y,sY in unkY[:K]:
    t=time.time(); rY=ctile2(Y,sY,LIM2); 
    print("Yunk",Y,sY,"->",rY if not rY else "TILED","%.1fs"%(time.time()-t)); sys.stdout.flush()
    if rY:
        rX=ctile2(X,sX,LIM2); print("   X",X,sX,"->",rX if not rX else "TILED")
        if rX: print("FOUND",X,sX,rX,Y,sY,rY); sys.exit(0)
