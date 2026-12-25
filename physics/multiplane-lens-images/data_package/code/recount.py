"""Independent recount of the record lenses. Own code: ray by ray through the planes, forward-mode derivatives, many-start Newton,
then 40-digit refinement. Gives a lower bound on the number of images, not a proof of completeness."""
import numpy as np,json,os
from fractions import Fraction as Fr
import sys;pass   # mpmath
import mpmath as mp
mp.mp.dps=40
D=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','cert/')
def load(f):
    d=json.load(open(D+f));F=lambda s:float(Fr(s));K=len(d['m']);B={}
    if K==2:B[0,1]=Fr(d['beta'])
    else:
        t=[Fr(s) for s in d['t']];B={(j,k):(t[k]-t[j])/(t[k]*(1-t[j])) for j in range(K) for k in range(j+1,K)}
    return d,K,B
def lensmap(x,P,B,Y,conj):   # value and the two Wirtinger derivatives
    A=[];s=x;sx=1+0*x;sb=0*x
    for k,pl in enumerate(P):
        u=x;ux=1+0*x;ub=0*x
        for j in range(k): u=u-B[j,k]*A[j][0];ux=ux-B[j,k]*A[j][1];ub=ub-B[j,k]*A[j][2]
        R=sum(m/(u-p) for m,p in pl);Rp=sum(-m/(u-p)**2 for m,p in pl)
        a=(conj(R),conj(Rp*ub),conj(Rp*ux));A.append(a);s=s-a[0];sx=sx-a[1];sb=sb-a[2]
    return s-Y,sx,sb
def newton(x,P,B,Y,conj):
    f,a,b=lensmap(x,P,B,Y,conj);det=a*conj(a)-b*conj(b);return f,det,(conj(a)*f-b*conj(f))/det
rng=np.random.default_rng(11)
def count(f,n=150000):
    d,K,B=load(f);Bf={k:float(v) for k,v in B.items()};c=lambda q:complex(float(Fr(q[0])),float(Fr(q[1])))
    P=[[(float(Fr(m)),c(p)) for m,p in zip(ms,ps)] for ms,ps in zip(d['m'],d['p'])];Y=c(d['y'])
    x=np.r_[3*(rng.uniform(-1,1,n)+1j*rng.uniform(-1,1,n)),P[0][0][1]+10**rng.uniform(-4,.3,n)*np.exp(2j*np.pi*rng.random(n))]
    for _ in range(100):
        _,_,s=newton(x,P,Bf,Y,np.conj);x=x-s*np.minimum(1,.1/np.abs(s))
    r,_,_=newton(x,P,Bf,Y,np.conj);x=x[np.abs(r)<1e-9];U=[]
    for z in x:
        if all(abs(z-w)>1e-6 for w in U): U.append(z)
    Pm=[[(mp.mpf(Fr(m).numerator)/Fr(m).denominator,mp.mpc(*[mp.mpf(Fr(q).numerator)/Fr(q).denominator for q in p])) for m,p in zip(ms,ps)] for ms,ps in zip(d['m'],d['p'])]
    Ym=mp.mpc(*[mp.mpf(Fr(q).numerator)/Fr(q).denominator for q in d['y']]);Bm={k:mp.mpf(v.numerator)/v.denominator for k,v in B.items()};V=[]
    for z in U:
        z=mp.mpc(z)
        for _ in range(6): r,det,s=newton(z,Pm,Bm,Ym,mp.conj);z-=s
        r,det,s=newton(z,Pm,Bm,Ym,mp.conj);assert abs(r)<1e-30;V.append((complex(z),float(det.real)))
    sep=min(abs(a[0]-b[0]) for i,a in enumerate(V) for b in V[:i])
    return dict(images=len(V),plus=sum(v[1]>0 for v in V),minus=sum(v[1]<0 for v in V),closest_pair=round(sep,5),smallest_det=round(min(abs(v[1]) for v in V),4),total_magnification=round(sum(1/abs(v[1]) for v in V),3))
with np.errstate(all='ignore'):
    for f in('lens12_14images.json','lens21_14images.json','lens111_16images.json','lens13_22images.json','lens13_20images.json','lens31_20images.json'): print(f,count(f),flush=True)
