# Independent recount written from Eq. (1) only: vectorised damped Newton from many starts, then 40-digit polish.
import numpy as np, sys, json
from fractions import Fraction as F
pass
import mpmath as mp; mp.mp.dps=40
def load(f):
    d=json.load(open(f)); q=lambda s: F(s)
    M=[[q(a) for a in r] for r in d['m']]; P=[[(q(a),q(b)) for a,b in r] for r in d['p']]; K=len(M)
    if 't' in d and d['t']: t=[q(a) for a in d['t']]; B={(j,k):(t[k]-t[j])/(t[k]*(1-t[j])) for j in range(K) for k in range(j+1,K)}
    else:
        b=d['beta']; B={(0,1):q(b)} if isinstance(b,str) else {(j,k):q(b[j][k]) for j in range(K) for k in range(j+1,K)}
    return M,P,B,(q(d['y'][0]),q(d['y'][1]))
def run(f,n=40000,seed=1):
    M,P,B,y=load(f);K=len(M)
    def ev(x,c,conj,one):
        # returns F and derivatives Fz, Fzb
        X=[];a=[];S=x*0;Sz=x*0;Szb=x*0;az=[];azb=[]
        for k in range(K):
            xk=x;z=one;zb=x*0
            for j in range(k): b=c(B[(j,k)]);xk=xk-b*a[j];z=z-b*az[j];zb=zb-b*azb[j]
            r=0;dr=0
            for m,(p,q) in zip(M[k],P[k]):
                d=xk-(c(p)+1j*c(q));r=r+c(m)/d;dr=dr-c(m)/d**2
            a.append(conj(r));az.append(conj(dr*zb));azb.append(conj(dr*z))
            S=S+a[k];Sz=Sz+az[k];Szb=Szb+azb[k]
        Y=c(y[0])+1j*c(y[1]); return x-S-Y,one-Sz,-Szb
    rng=np.random.default_rng(seed);R=4
    ctr=np.array([float(p)+1j*float(q) for r in P for p,q in r]); parts=[rng.uniform(-R,R,n)+1j*rng.uniform(-R,R,n)]
    for c0 in list(ctr)+[float(y[0])+1j*float(y[1]),0]: parts.append(c0+10**rng.uniform(-4,.6,n//4)*np.exp(2j*np.pi*rng.random(n//4)))
    x=np.concatenate(parts)
    with np.errstate(all='ignore'):
        for it in range(80):
            f0,A,Bb=ev(x,float,np.conj,1+0j); D=abs(A)**2-abs(Bb)**2; dx=-(np.conj(A)*f0-Bb*np.conj(f0))/D
            s=np.minimum(1,.3/np.maximum(abs(dx),1e-300)); x=x+s*dx
        f0,_,_=ev(x,float,np.conj,1+0j)
    x=x[np.isfinite(x)&(abs(f0)<1e-9)]
    sol=[];
    for r in np.unique(np.round(x,7)):
        if all(abs(r-s)>1e-6 for s in sol): sol.append(r)
    out=[];mu=mp.mpf(0);par=[0,0]
    for r in sol:
        z=mp.mpc(r)
        for _ in range(8):
            f0,A,Bb=ev(z,lambda v:mp.mpf(v.numerator)/v.denominator,mp.conj,mp.mpc(1)); D=abs(A)**2-abs(Bb)**2; z-=(mp.conj(A)*f0-Bb*mp.conj(f0))/D
        f0,A,Bb=ev(z,lambda v:mp.mpf(v.numerator)/v.denominator,mp.conj,mp.mpc(1));D=abs(A)**2-abs(Bb)**2
        if abs(f0)<1e-30 and all(abs(z-w)>1e-10 for w in out): out.append(z);mu+=1/D;par[D>0]+=1
    return len(out),par,mp.nstr(mu,12)
if __name__=='__main__':
    print(sys.argv[1].split('/')[-1],*run(sys.argv[1]))
