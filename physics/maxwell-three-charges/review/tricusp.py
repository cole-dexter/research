import numpy as np
rng=np.random.default_rng(3)
def selfint(p):
    # closed polyline p (N,2); count pairs of non-adjacent segments that properly cross
    N=len(p); a=p; b=np.roll(p,-1,axis=0); d=b-a
    cr=lambda u,v:u[...,0]*v[...,1]-u[...,1]*v[...,0]
    A=a[:,None,:];D=d[:,None,:];C=a[None,:,:];E=d[None,:,:]
    den=cr(D,E); w=C-A
    with np.errstate(divide='ignore',invalid='ignore'):
        t=cr(w,E)/den; s=cr(w,D)/den
    hit=(t>0)&(t<1)&(s>0)&(s<1)
    i,j=np.nonzero(hit); k=(j-i)%N
    ok=(k>1)&(k<N-1)&(i<j)
    return int(ok.sum())
def curve(ks,a,b,N,per=np.pi):
    th=np.arange(N)*per/N
    h=np.zeros(N);hp=np.zeros(N);R=np.zeros(N)
    for k,ak,bk in zip(ks,a,b):
        h+=(ak*np.cos(k*th)+bk*np.sin(k*th))/(1-k*k); hp+=k*(-ak*np.sin(k*th)+bk*np.cos(k*th))/(1-k*k)
        R+=ak*np.cos(k*th)+bk*np.sin(k*th)
    p=np.stack([h*np.cos(th)-hp*np.sin(th),h*np.sin(th)+hp*np.cos(th)],1)
    return th,R,p
def nsign(R,antiper=True):
    s=np.sign(R); c=int((s[1:]*s[:-1]<0).sum())
    c+= int((-s[0] if antiper else s[0])*s[-1]<0)
    return c
N=500;ks=np.array([3,5,7,9,11,13])
stats={}
for trial in range(2500):
    decay=rng.choice([0.2,0.5,1.0,1.5])
    a=rng.normal(size=len(ks))*np.exp(-decay*np.arange(len(ks)));b=rng.normal(size=len(ks))*np.exp(-decay*np.arange(len(ks)))
    th,R,p=curve(ks,a,b,N)
    n=nsign(R)
    if n>5: continue
    if n==3 and np.abs(R).min()<1e-9: continue
    si=selfint(p)
    key=(n,si>0); stats[key]=stats.get(key,0)+1
print("random odd-harmonic h (k=3..13): (sign changes of R per pi, self-intersecting?) ->count:",dict(sorted(stats.items())))
# near-extremal: 3 sign changes but R nearly touching zero elsewhere (search for close to 5 changes)
cnt=0;viol=0
for trial in range(6000):
    a=rng.normal(size=3)*[1,1,.6];b=rng.normal(size=3)*[1,1,.6]
    th,R,p=curve(ks[:3],a,b,400)
    if nsign(R)!=3: continue
    # count local extrema of R as 'near-degenerate' measure
    dR=np.diff(R); ext=int((dR[1:]*dR[:-1]<0).sum())
    if ext>=4:
        cnt+=1; th,R,p=curve(ks[:3],a,b,700)
        if nsign(R)==3 and selfint(p)>0: viol+=1
print("3-sign-change cases with wiggly R (>=4 extrema):",cnt,"self-intersecting:",viol)
# counterexample A: R vanishing on an interval, 3 sign changes -> p constant on interval
N=3000; th=np.arange(N)*np.pi/N
def bump(t,c,w):
    x=(t-c)/w; out=np.zeros_like(t); m=np.abs(x)<1; out[m]=np.exp(-1/(1-x[m]**2)); return out
# R on [0,pi): + bump, - bump, + bump, zero on [2.2,pi); must be orthogonal to e^{i th} on [0,pi): solve amplitudes
B=[bump(th,.4,.35),-bump(th,1.1,.35),bump(th,1.8,.35)]
A=np.array([[ (Bi*np.cos(th)).sum() for Bi in B],[(Bi*np.sin(th)).sum() for Bi in B]])
u,s,vt=np.linalg.svd(A); c=vt[-1]; c=c*np.sign(c[0])
print("amplitudes for closure (need all >0):",c)
R=sum(ci*Bi for ci,Bi in zip(c,B))
# integrate p' = R n'
dp=np.stack([-R*np.sin(th),R*np.cos(th)],1)*(np.pi/N); p=np.cumsum(dp,0)
print("closure error",np.abs(p[-1]).max(),"sign changes per period (antiperiodic count):",nsign(np.where(np.abs(R)<1e-14,0,R)[np.abs(R)>1e-14]),
      "p constant on theta in [2.2,pi): spread",np.ptp(p[th>2.2],axis=0).max())
# counterexample B: rotation 3pi with h antiperiodic of period 3pi, R with 3 sign changes per 3pi
N=900; th=np.arange(N)*3*np.pi/N
for (k,name) in [(1/3,"R=cos(th/3): 1 cusp, rotation 3pi"),(None,"3 cusps, rotation 3pi")]:
    if k: comps=[(1/3,1.0,0.0)]
    else: comps=[(1/3,0.0,0.0),(5/3,1.0,0.3),(7/3,0.0,0.0)]  # cos(5th/3): 5 changes; use mix below
    if not k: comps=[(1/3,1.0,0.0),(5/3,1.2,0.0)]
    h=sum(a*np.cos(q*th)/(1-q*q)+b*np.sin(q*th)/(1-q*q) for q,a,b in comps)
    hp=sum((-a*q*np.sin(q*th)+b*q*np.cos(q*th))/(1-q*q) for q,a,b in comps)
    R=sum(a*np.cos(q*th)+b*np.sin(q*th) for q,a,b in comps)
    p=np.stack([h*np.cos(th)-hp*np.sin(th),h*np.sin(th)+hp*np.cos(th)],1)
    print(name,": sign changes",nsign(R),"self-intersections",selfint(p))
