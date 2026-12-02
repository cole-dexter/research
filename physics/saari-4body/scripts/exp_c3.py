# focused version of (c): starts are perturbed relative equilibria (regular polygon), shorter window, same objective.
import numpy as np, sys, time
from scipy.optimize import minimize
import exp_c2 as C
def search(m,delta,seed,label,budget,T=8.0,amp=0.35):
    n=len(m); m_=np.array(m,float); prep,stats0,obj0=C.make(m)
    iu=np.triu_indices(n,1)
    def stats(p):
        X,V=prep(p); Y,ok=C.integrate(np.concatenate([X.ravel(),V.ravel()]),m_,T,300,1e-10,60000)
        if not ok: return None
        Xs=Y[:,:2*n].reshape(300,n,2); Icm=(m_[None,:,None]*Xs**2).sum((1,2)); R=np.sqrt(((Xs[:,iu[0],:]-Xs[:,iu[1],:])**2).sum(-1))
        return Icm.std()/Icm.mean(), np.sqrt(np.mean((R.std(0)/R.mean(0))**2)), R.min(), R.max()
    def obj(p):
        s=stats(p)
        if s is None: return 10.0
        sI,sR,rmin,rmax=s; pen=0.0
        if rmax>4: pen+=(rmax-4)**2
        if rmin<0.15: pen+=100*(0.15-rmin)**2
        if sR<delta: pen+=100*(delta-sR)**2/delta**2
        return np.log10(sI+1e-16)+pen
    rng=np.random.default_rng(seed); best=[]; t0=time.time(); done=0
    ang=2*np.pi*np.arange(n)/n; X0=np.stack([np.cos(ang),np.sin(ang)],1); V0=np.stack([-np.sin(ang),np.cos(ang)],1)
    while time.time()-t0<budget:
        p0=np.concatenate([(X0+amp*rng.normal(size=(n,2))).ravel(),(V0+amp*rng.normal(size=(n,2))).ravel()])
        res=minimize(obj,p0,method='Nelder-Mead',options=dict(maxiter=2500,xatol=1e-9,fatol=1e-11,adaptive=True))
        st=stats(res.x); done+=1
        if st is not None: best.append((res.fun,)+st)
    best.sort()
    print('%s masses=%s T=%.0f required shape variation >= %.2f  starts=%d  (%.0fs)'%(label,m,T,delta,done,time.time()-t0))
    for b in best[:4]: print('   obj=%.3f  std(I)/I=%.3e  shape-variation=%.3e  rmin=%.3f rmax=%.3f'%b)
    ok=[b for b in best if b[2]>=0.95*delta and b[3]>=0.149 and b[4]<=4.01]
    if ok: print('   feasible optima: %d; min std(I)/I = %.3e, median = %.3e'%(len(ok),min(b[1] for b in ok),np.median([b[1] for b in ok])))
    sys.stdout.flush()
if __name__=='__main__':
    B=float(sys.argv[1])
    search([1.,1.,1.],0.1,1,'n=3 control',B*0.6)
    search([1.,1.,1.,1.],0.1,2,'n=4 equal',B)
    search([1.,2.,3.,4.],0.1,3,'n=4 unequal',B)
    search([1.,1.,1.],0.3,4,'n=3 control',B*0.6)
    search([1.,1.,1.,1.],0.3,5,'n=4 equal',B)
