import itertools, random, math, sys
import numpy as np
def chambers2(lines):
    # lines: (a,b,c): a x + b y - c
    n=len(lines); S=set()
    for i,j in itertools.combinations(range(n),2):
        A=np.array([lines[i][:2],lines[j][:2]],float); c=np.array([lines[i][2],lines[j][2]],float)
        v=np.linalg.solve(A,c)
        base=[]
        for k in range(n):
            if k in (i,j): base.append(None); continue
            val=lines[k][0]*v[0]+lines[k][1]*v[1]-lines[k][2]
            assert abs(val)>1e-9
            base.append(val>0)
        for si in (False,True):
            for sj in (False,True):
                b=base[:]; b[i]=si; b[j]=sj; S.add(tuple(b))
    return sorted(S)
def realchoose(x,i):
    p=1.0
    for j in range(i): p*=(x-j)
    return p/math.factorial(i)
def bsum(x,r): return sum(realchoose(x,i) for i in range(r))
def kfor(s,d):
    # solve bsum(k,d+1)=s for k>=d-1 by bisection; return None if s<bsum(d-1,d+1)
    lo=d-1
    if bsum(lo,d+1)>s+1e-12: return None
    hi=lo+1
    while bsum(hi,d+1)<s: hi*=2
    for _ in range(200):
        mid=(lo+hi)/2
        if bsum(mid,d+1)<s: lo=mid
        else: hi=mid
    return (lo+hi)/2
def test(ch,d):
    N=len(ch); idx={c:i for i,c in enumerate(ch)}
    nb=[0]*N
    for i,c in enumerate(ch):
        for k in range(len(c)):
            c2=list(c); c2[k]=not c2[k]; c2=tuple(c2)
            if c2 in idx: nb[i]|=1<<idx[c2]
    best={}
    for s in range(1,N//2+1):
        mb=10**9
        for comb in itertools.combinations(range(N),s):
            m=0
            for x in comb: m|=1<<x
            b=0
            for x in comb: b+=bin(nb[x]&~m).count('1')
            if b<mb: mb=b
        k=kfor(s,d)
        if k is not None:
            need=bsum(k,d)
            if mb<need-1e-9: print("COUNTEREX s",s,"minbound",mb,"need",need)
        best[s]=mb
    return best
random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 0)
n=int(sys.argv[1])
for trial in range(int(sys.argv[3]) if len(sys.argv)>3 else 3):
    lines=[(random.gauss(0,1),random.gauss(0,1),random.gauss(0,1)) for _ in range(n)]
    ch=chambers2(lines)
    print(n,len(ch),test(ch,2)); sys.stdout.flush()

def chambers3(planes):
    n=len(planes); S=set()
    for T in itertools.combinations(range(n),3):
        A=np.array([planes[i][:3] for i in T],float); c=np.array([planes[i][3] for i in T],float)
        v=np.linalg.solve(A,c)
        base=[]
        for k in range(n):
            if k in T: base.append(None); continue
            val=np.dot(planes[k][:3],v)-planes[k][3]
            base.append(val>0)
        for sg in itertools.product((False,True),repeat=3):
            b=base[:]
            for t,s in zip(T,sg): b[t]=s
            S.add(tuple(b))
    return sorted(S)
