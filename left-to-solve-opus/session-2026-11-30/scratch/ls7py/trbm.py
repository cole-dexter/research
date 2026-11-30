import random, math, itertools
def cross(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
def hull(pts):
    pts=sorted(set(pts))
    if len(pts)<=2: return pts
    lo=[];up=[]
    for p in pts:
        while len(lo)>=2 and cross(lo[-2],lo[-1],p)<=0: lo.pop()
        lo.append(p)
    for p in reversed(pts):
        while len(up)>=2 and cross(up[-2],up[-1],p)<=0: up.pop()
        up.append(p)
    return lo[:-1]+up[:-1]
def onseg(p,a,b):
    return cross(a,b,p)==0 and min(a[0],b[0])<=p[0]<=max(a[0],b[0]) and min(a[1],b[1])<=p[1]<=max(a[1],b[1])
def tr(A):
    A=set(A); H=hull(list(A))
    if len(H)<3: return None
    b=0
    for p in A:
        if any(onseg(p,H[i],H[(i+1)%len(H)]) for i in range(len(H))): b+=1
    i=len(A)-b
    return 2*i+b-2
random.seed(7)
best=(1e9,None)
for trial in range(200000):
    k1=random.randint(3,6); k2=random.randint(3,6); R=random.choice([2,3,4,6])
    A=set((random.randint(0,R),random.randint(0,R)) for _ in range(k1))
    B=set((random.randint(0,R),random.randint(0,R)) for _ in range(k2))
    ta=tr(A); tb=tr(B)
    if ta is None or tb is None: continue
    S=set((a[0]+b[0],a[1]+b[1]) for a in A for b in B)
    ts=tr(S)
    gap=math.sqrt(ts)-math.sqrt(ta)-math.sqrt(tb)
    if gap<best[0]: best=(gap,(sorted(A),sorted(B),ta,tb,ts))
    if gap < -1e-12:
        print('COUNTEREXAMPLE',sorted(A),sorted(B),ta,tb,ts); break
print(best)
