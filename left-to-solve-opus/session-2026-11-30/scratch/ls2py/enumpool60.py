import sys, math, time, ctypes, random
sys.path.insert(0,'.')
from ctiler import ctile2
lib7=ctypes.CDLL('/tmp/claude-0/wf/scratch/ls2c/libtiler7.so')
lib7.enumpool.restype=ctypes.c_int
lib7.enumpool.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_int),ctypes.c_longlong,ctypes.c_ulonglong,ctypes.c_int,ctypes.POINTER(ctypes.c_uint64),ctypes.c_int]
lib7.lastnodes.restype=ctypes.c_longlong
def enumpool(pool,s,lim,seed=1,rnd=0,maxo=20000):
    ks=sorted(pool,reverse=True); n=len(ks)
    arr=(ctypes.c_int*n)(*ks); out=(ctypes.c_uint64*maxo)()
    c=lib7.enumpool(s,n,arr,int(lim),seed,rnd,out,maxo)
    return [frozenset(ks[i] for i in range(n) if out[j]>>i&1) for j in range(c)]
if __name__=="__main__":
    N=int(sys.argv[1]); s1=int(sys.argv[2]); LIM=float(sys.argv[3]); LIM2=float(sys.argv[4])
    T=N*(N+1)*(N+2)//3; s2=math.isqrt(T-s1*s1); assert s1*s1+s2*s2==T
    pool=list(range(1,N+1))
    t0=time.time()
    sets=enumpool(pool,s1,LIM)
    print("sets",len(sets),"nodes",lib7.lastnodes(),"%.0fs"%(time.time()-t0)); sys.stdout.flush()
    for A in sets:
        B=sorted(set(pool)-A)
        if not B or max(B)+2>s2: continue
        rB=ctile2(B,s2,LIM2)
        if rB:
            print("FOUND",sorted(A),s1,"B",B,s2,rB); sys.stdout.flush(); break
    print("done %.0fs"%(time.time()-t0))
