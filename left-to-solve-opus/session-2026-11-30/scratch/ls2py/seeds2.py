import sys, math, time
import numpy as np
sys.path.insert(0,'.')
from ctiler import ctile2
M=int(sys.argv[1]); LIM=float(sys.argv[2])
ar=np.array([k*(k+1) for k in range(1,M+1)],dtype=np.int64)
sums=np.zeros(1<<M,dtype=np.int64)
for i in range(M): sums[1<<i:1<<(i+1)]=sums[0:1<<i]+ar[i]
r=np.floor(np.sqrt(sums.astype(np.float64))+0.5).astype(np.int64)
mx=np.zeros(1<<M,dtype=np.int64)
for i in range(M): mx[1<<i:1<<(i+1)]=i+1
ok=np.nonzero((r*r==sums)&(r>=mx+2))[0]
print("cands",len(ok)); sys.stdout.flush()
t0=time.time()
for c,mask in enumerate(ok):
    mask=int(mask)
    S=[i+1 for i in range(M) if mask>>i&1]
    s=int(r[mask])
    res=ctile2(S,s,LIM)
    if res: print("SEED",s,S,res)
    elif res is None: print("UNK",s,S)
    if c%1000==0: print("progress",c,"%.0fs"%(time.time()-t0))
    sys.stdout.flush()
print("done")
