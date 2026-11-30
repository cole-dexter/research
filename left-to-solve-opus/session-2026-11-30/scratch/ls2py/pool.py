import sys, math, time, ctypes, random
sys.path.insert(0,'.')
from ctiler import ctile2
lib5=ctypes.CDLL('/tmp/claude-0/wf/scratch/ls2c/libtiler5.so')
lib5.tilepool.restype=ctypes.c_int
lib5.tilepool.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_int),ctypes.c_longlong,ctypes.c_ulonglong,ctypes.POINTER(ctypes.c_int),ctypes.POINTER(ctypes.c_int)]
def tilepool(pool,s,lim,seed):
    ks=sorted(pool,reverse=True); n=len(ks)
    arr=(ctypes.c_int*n)(*ks); u=(ctypes.c_int*n)(); out=(ctypes.c_int*(4*n))()
    r=lib5.tilepool(s,n,arr,int(lim),seed,u,out)
    if r!=1: return None
    return {ks[i]:tuple(out[4*i:4*i+4]) for i in range(n) if u[i]}
N=int(sys.argv[1]); s1=int(sys.argv[2]); LIM=float(sys.argv[3]); LIM2=float(sys.argv[4]); TMAX=float(sys.argv[5]); seed0=int(sys.argv[6])
T=N*(N+1)*(N+2)//3; s2=math.isqrt(T-s1*s1); assert s1*s1+s2*s2==T
pool=list(range(1,N+1))
t0=time.time(); seen=set(); tries=0; ok1=0
rng=random.Random(seed0)
while time.time()-t0<TMAX:
    tries+=1
    r=tilepool(pool,s1,LIM,rng.getrandbits(63)|1)
    if not r: continue
    ok1+=1
    A=frozenset(r.keys())
    if A in seen: continue
    seen.add(A)
    B=sorted(set(pool)-A)
    if not B: continue
    if max(B)+2>s2: continue
    rB=ctile2(B,s2,LIM2)
    if rB:
        print("FOUND N",N,"A side",s1,sorted(A),r,"B side",s2,B,rB); sys.stdout.flush(); break
    if len(seen)%50==0: print("distinct A",len(seen),"tries",tries,"%.0fs"%(time.time()-t0)); sys.stdout.flush()
print("end tries",tries,"ok1",ok1,"distinct",len(seen))
