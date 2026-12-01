import numpy as np, warnings; warnings.simplefilter('ignore')
from kern import *
rng=np.random.default_rng(7)
c_=lambda t:t*(3*t+1)/((t+1)*(3*t+2))
# ---- (22) and shape of f_L, on a (L,t) grid
Ls=np.concatenate([10**np.linspace(-2,6,161),[2.0,2.0001,3,4,5,6,7]])
ts=np.concatenate([10**np.linspace(-3,4,281)]); t1=1+np.concatenate([[0],10**np.linspace(-6,5,331)])
m22=np.inf; mf=[np.inf]*3; mBA=np.inf
for L in Ls:
    A=ker('A',ts,L); B=ker('B',ts,L); m22=min(m22,np.min(A/B-c_(ts)) ); mBA=min(mBA,np.min((B-A)/B),np.min(A/B))
    fl=ker('f',t1,L); f1=-ker('f1',t1,L); f2=ker('f2',t1,L)
    mf=[min(mf[0],np.min(fl*t1**3)),min(mf[1],np.min(f1*t1**4)),min(mf[2],np.min(f2*t1**5))]
print('(22) min (A_L/B_L - c(t)) over grid:',m22,'  min of (B-A)/B and A/B:',mBA)
print('f_L>0, -f_L\'>0, f_L\'\'>0 on t>=1 (scaled minima):',mf)
# shape of f_L fails below 1? (just informational: where does f_L stop being decreasing/convex)
for L in (2.0,10.,1e3):
    tt=np.linspace(0.2,1,801); print('  L=%g: f_L\'\'>0 down to t=%.3f, f_L\'<0 down to t=%.3f, f_L>0 down to t=%.3f'%(L,tt[ker('f2',tt,L)>0].min(),tt[ker('f1',tt,L)<0].min(),tt[ker('f',tt,L)>0].min()))
# ---- scalar constants
for L in (2.0,2.5,4,10,100,1e4):
    U1=ker('U',1.0,L); D=ker('k',1.0,L)+2*np.log(2)/L
    print('L=%g U(1)=%.12f D=%.12f deltaU=%.3e <= 2/(L+1)^2=%.3e'%(L,U1,D,1-U1,2/(L+1)**2))
# ---- F_L(b) on a grid
Finf=lambda b: latsum('f',1.0,1e9)*0  # placeholder
def F(b):
    from scipy.integrate import quad
    I=lambda nm,d: quad(lambda s: float(DENS[nm](s))*d/np.expm1(d*s) if s>0 else 0.,0,80/min(d,1)+80,epsabs=1e-15,epsrel=1e-13,limit=400,points=[1,5,20])[0]
    return I('f',1.0)+I('g',b)-9/4+1.5*b
def FL(b,L):
    U1=ker('U',1.0,L); D=ker('k',1.0,L)+2*np.log(2)/L
    return latsum('f',1.0,L)+latsum('g',b,L)-(1-b/4)*U1-1.25*(1-b)*D
print('F(0.7)=%.12f F(1)=%.2e'%(F(0.7),F(1.0)))
bs=np.concatenate([np.linspace(0.7,0.99,59),1-10**np.linspace(-2,-6,9)]); Fv=np.array([F(b) for b in bs])
print('F convex on grid (min 2nd diff on uniform part):',np.diff(Fv[:59],2).min())
worst37=-np.inf; worstFL=-np.inf; arg=None
LL=np.concatenate([[2.0,2.001,2.01,2.1,2.25,2.5,3,3.5,4,5,6,7,8,10,15,20,30,50,100,300,1e3,1e4,1e5,1e6]])
for L in LL:
    for b,Fb in zip(bs,Fv):
        fl=FL(b,L); worst37=max(worst37,(fl-Fb-(1-b)/18)/(1-b))
        if fl/(1-b)>worstFL: worstFL=fl/(1-b); arg=(L,b)
print('(37): max of [F_L(b)-F(b)-(1-b)/18]/(1-b) =',worst37,' (must be <=0)')
print('max over L>=2, b in [0.7,1) of F_L(b)/(1-b) =',worstFL,'at (L,b)=',arg,' (must be <0)')
# informational: is the preliminary step b>0.7 needed? sign of F_L(b) for small b
for L in (2.0,3.0,10.,1e3):
    row=[(b,round(FL(b,L),5)) for b in (0.05,0.1,0.2,0.3,0.4,0.5,0.6,0.7)]
    print('  L=%g F_L(b):'%L,row)
# (25) region check
bb=np.linspace(0.001,1,2000); ok=(2*bb-1)>c_(bb)*(2-bb); print('(25) holds only for b >',bb[ok].min())
