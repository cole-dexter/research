import sys, math, itertools, time
sys.path.insert(0,'/tmp/claude-0/wf/scratch/ls2py')
from oblong import tile
import numpy as np
LIM=float(sys.argv[3]) if len(sys.argv)>3 else 2e5
cache={}
def tileable(B,s):
    key=tuple(B)
    if key in cache: return cache[key]
    r=tile(list(B),s,limit=LIM)
    cache[key]=r
    return r
def blocks_with_max(R, m):
    # R: sorted list of available elements (excluding m), all < m
    out=[]
    L=len(R)
    ar=np.array([k*(k+1) for k in R],dtype=np.int64)
    sums=np.zeros(1<<L,dtype=np.int64)
    for i in range(L):
        sums[1<<i:1<<(i+1)]=sums[0:1<<i]+ar[i]
    A=sums+m*(m+1)
    r=np.floor(np.sqrt(A.astype(np.float64))+0.5).astype(np.int64)
    ok=(r*r==A)&(r>=m+2)
    for idx in np.nonzero(ok)[0]:
        B=[R[i] for i in range(L) if idx>>i&1]+[m]
        out.append((B,int(r[idx])))
    return out
found=None
stats={'tests':0}
def solve(R, parts, depth):
    global found
    if not R:
        if len(parts)>=2:
            found=list(parts); return True
        return False
    m=R[-1]; rest=R[:-1]
    if len(rest)>22: return False
    bl=blocks_with_max(rest,m)
    # prefer blocks with more pieces (more tileable)
    bl.sort(key=lambda b:-len(b[0]))
    for B,s in bl:
        if len(B)==len(R) and not parts: continue  # whole set as single part: still allowed only if >=2 parts later; skip
        # quick check: remainder must have elements
        Rn=[k for k in R if k not in B]
        stats['tests']+=1
        t=tileable(B,s)
        if not t: continue
        parts.append((B,s,t))
        if solve(Rn,parts,depth+1): return True
        parts.pop()
    return False
lo=int(sys.argv[1]); hi=int(sys.argv[2])
for N in range(lo,hi+1):
    t0=time.time()
    ok=solve(list(range(1,N+1)),[],0)
    print("N",N,"found" if ok else "none", "tests",stats['tests'], "time %.1f"%(time.time()-t0)); sys.stdout.flush()
    if ok:
        for B,s,t in found: print("  part",B,"side",s,"tiling",t)
        sys.stdout.flush()
        break
