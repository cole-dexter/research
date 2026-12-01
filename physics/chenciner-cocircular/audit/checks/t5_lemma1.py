"""Lemma 1 (weighted quadrature): (8), monotonicity of V,R, and (9), on random convex decreasing kernels
(mixtures of triangles (z-u)_+, exponentials, shifted power laws) and random admissible sources."""
import numpy as np
from scipy.special import zeta
rng=np.random.default_rng(11)
def mk():
    kind=rng.integers(0,3); 
    if kind==0:
        z=10**rng.uniform(-2,3,rng.integers(1,6)); w=rng.uniform(0,1,len(z))
        phi=lambda u:(w*np.maximum(z-np.asarray(u,float)[...,None],0)).sum(-1)
        def lat(t,s,j0):  # s*sum_{j>=j0} phi(t+js)
            J=int(max(z)/s)+3
            if J>3000:
                A0=np.maximum(z-t,0); mm=np.floor(A0/s); return (w*(s*mm*A0-0.5*s*s*mm*(mm+1)+(s*A0 if j0==0 else 0))).sum()
            j=np.arange(j0,J+1); return s*phi(t+j*s).sum()
    elif kind==1:
        u0=10**rng.uniform(-3,2,rng.integers(1,4)); w=rng.uniform(0,1,len(u0))
        phi=lambda u:(w*np.exp(-u0*np.asarray(u,float)[...,None])).sum(-1)
        lat=lambda t,s,j0:(w*s*np.exp(-u0*(t+j0*s))/(-np.expm1(-u0*s))).sum()
    else:
        p=rng.uniform(1.2,6); e=10**rng.uniform(-3,1)
        phi=lambda u:(np.asarray(u,float)+e)**(-p)
        lat=lambda t,s,j0:s*s**(-p)*zeta(p,(t+e)/s+j0)
    return phi,lat
v8=vm=v9=-np.inf; n9=0; tight=np.inf
for it in range(120000):
    phi,lat=mk()
    t=10**rng.uniform(-3,2) if rng.uniform()<0.9 else 0.0; s=10**rng.uniform(-3,2); h=s*10**rng.uniform(-2,2)
    V=lambda t,s:lat(t,s,0); R=lambda t,s:lat(t,s,1)
    if t>0:
        lhs=min(s,h)*phi(t)+V(t+h,h); rhs=V(t,s); v8=max(v8,(lhs-rhs)/rhs) if rhs>1e-250 else v8  # skip denormal underflow
        s2=s*(1+rng.uniform(0,2)); vm=max(vm,(V(t,s)-V(t,s2))/max(V(t,s2),1e-300))
    s2=s*(1+rng.uniform(0,2)); r1,r2=R(t,s),R(t,s2); vm=max(vm,(r2-r1)/max(r1,1e-300))
    # (9)
    m=rng.integers(1,41); mode=rng.integers(0,4)
    gaps=10**rng.uniform(-3,1,m) if mode<2 else (np.ones(m)*10**rng.uniform(-2,1)*(1+ (10**rng.uniform(-8,-1))*rng.normal(size=m)*(mode==3)))
    gaps=np.abs(gaps)+1e-12; tt=np.cumsum(gaps); nxt=np.append(gaps[1:],np.inf)
    q=np.minimum(gaps,nxt); q[-1]=gaps[-1]
    if mode==0: q=q*rng.uniform(0,1,m)
    d=tt[0]*(1 if rng.uniform()<0.5 else rng.uniform(0.01,1))
    lhs=(q*phi(tt)).sum(); rhs=R(0.0,d)
    if rhs>0: v9=max(v9,(lhs-rhs)/rhs); tight=min(tight,(rhs-lhs)/rhs); n9+=1
print('(8) max rel violation',v8,'\nmonotonicity max rel violation',vm,'\n(9) max rel violation',v9,' tested',n9,' tightest slack',tight)
