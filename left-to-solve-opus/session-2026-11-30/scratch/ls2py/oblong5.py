import sys, math, time, ctypes
import numpy as np
lib=ctypes.CDLL('/tmp/claude-0/wf/scratch/ls2c/libtiler2.so')
lib.tile.restype=ctypes.c_int
lib.tile.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_int),ctypes.c_longlong,ctypes.POINTER(ctypes.c_int)]
LIM=int(float(sys.argv[3])) if len(sys.argv)>3 else 10**7
cache={}
def ctile(B,s,lim=LIM):
    key=tuple(B)
    if key in cache: return cache[key]
    ks=sorted(B,reverse=True)
    arr=(ctypes.c_int*len(ks))(*ks); out=(ctypes.c_int*(4*len(ks)))()
    r=lib.tile(s,len(ks),arr,lim,out)
    res=None
    if r==1: res={ks[i]:tuple(out[4*i:4*i+4]) for i in range(len(ks))}
    elif r==0: res=False
    cache[key]=res
    return res
def blocks_with_max(R, m):
    L=len(R)
    ar=np.array([k*(k+1) for k in R],dtype=np.int64)
    sums=np.zeros(1<<L,dtype=np.int64)
    for i in range(L):
        sums[1<<i:1<<(i+1)]=sums[0:1<<i]+ar[i]
    A=sums+m*(m+1)
    r=np.floor(np.sqrt(A.astype(np.float64))+0.5).astype(np.int64)
    ok=(r*r==A)&(r>=m+2)
    out=[]
    for idx in np.nonzero(ok)[0]:
        B=[R[i] for i in range(L) if idx>>i&1]+[m]
        out.append((B,int(r[idx])))
    return out
found=None; stats={'tests':0,'unk':0}
def solve(R, parts):
    global found
    if not R:
        if len(parts)>=2: found=list(parts); return True
        return False
    m=R[-1]; rest=R[:-1]
    bl=blocks_with_max(rest,m)
    bl.sort(key=lambda b:-len(b[0]))
    for B,s in bl:
        if not parts and len(B)==len(R): continue
        stats['tests']+=1
        t=ctile(B,s)
        if t is None: stats['unk']+=1
        if not t: continue
        Rn=[k for k in R if k not in B]
        parts.append((B,s,t))
        if solve(Rn,parts): return True
        parts.pop()
    return False
lo=int(sys.argv[1]); hi=int(sys.argv[2])
for N in range(lo,hi+1):
    t0=time.time(); stats['tests']=0; stats['unk']=0
    ok=solve(list(range(1,N+1)),[])
    print("N",N,"found" if ok else "none","tests",stats['tests'],"unknown",stats['unk'],"time %.1f"%(time.time()-t0)); sys.stdout.flush()
    if ok:
        for B,s,t in found: print("  part",B,"side",s,"tiling",t)
        sys.stdout.flush(); break
