# (c) numerical search with a numba Dormand-Prince integrator: minimise std(I)/I over initial conditions (planar),
# under a lower bound delta on the shape variation (rms relative std of the r_ij) and bounds on r_min, r_max.
import numpy as np, sys, time, numba as nb
from scipy.optimize import minimize
@nb.njit(cache=True)
def rhs(y,m,out):
    n=m.shape[0]
    for i in range(2*n): out[i]=y[2*n+i]; out[2*n+i]=0.0
    for i in range(n):
        for j in range(i+1,n):
            dx=y[2*j]-y[2*i]; dy=y[2*j+1]-y[2*i+1]; r2=dx*dx+dy*dy; r3=r2*np.sqrt(r2)
            out[2*n+2*i]+=m[j]*dx/r3; out[2*n+2*i+1]+=m[j]*dy/r3; out[2*n+2*j]-=m[i]*dx/r3; out[2*n+2*j+1]-=m[i]*dy/r3
@nb.njit(cache=True)
def integrate(y0,m,T,N,tol,maxsteps):
    c2,c3,c4,c5=1/5,3/10,4/5,8/9
    d=y0.shape[0]; Y=np.zeros((N,d)); y=y0.copy(); Y[0]=y; t=0.0; h=1e-3; dtout=T/(N-1); steps=0
    k1=np.zeros(d);k2=np.zeros(d);k3=np.zeros(d);k4=np.zeros(d);k5=np.zeros(d);k6=np.zeros(d);k7=np.zeros(d)
    for io in range(1,N):
        tend=io*dtout
        while t<tend-1e-14:
            if steps>maxsteps: return Y,False
            hh=min(h,tend-t)
            rhs(y,m,k1)
            rhs(y+hh*(k1/5),m,k2)
            rhs(y+hh*(3*k1/40+9*k2/40),m,k3)
            rhs(y+hh*(44*k1/45-56*k2/15+32*k3/9),m,k4)
            rhs(y+hh*(19372*k1/6561-25360*k2/2187+64448*k3/6561-212*k4/729),m,k5)
            rhs(y+hh*(9017*k1/3168-355*k2/33+46732*k3/5247+49*k4/176-5103*k5/18656),m,k6)
            ynew=y+hh*(35*k1/384+500*k3/1113+125*k4/192-2187*k5/6784+11*k6/84)
            rhs(ynew,m,k7)
            err=hh*(71*k1/57600-71*k3/16695+71*k4/1920-17253*k5/339200+22*k6/525-k7/40)
            e=0.0
            for i in range(d): e=max(e,abs(err[i])/(tol*(1+abs(y[i]))))
            steps+=1
            if e<=1.0:
                y=ynew; t+=hh
            fac=0.9*(1.0/max(e,1e-10))**0.2
            h=hh*min(5.0,max(0.2,fac))
        Y[io]=y
    return Y,True
def make(m):
    n=len(m); m=np.array(m,float); M=m.sum(); iu=np.triu_indices(n,1)
    def prep(p):
        X=p[:2*n].reshape(n,2).copy(); V=p[2*n:].reshape(n,2).copy()
        X-=m@X/M; V-=m@V/M
        X/=np.sqrt((m[:,None]*X**2).sum()); V-=((m[:,None]*X*V).sum())*X
        D=X[None,:,:]-X[:,None,:]; r=np.sqrt((D**2).sum(-1))[iu]; Uv=(m[iu[0]]*m[iu[1]]/r).sum(); Kv=0.5*(m[:,None]*V**2).sum()
        return X,V*np.sqrt(Uv/(2*Kv))
    def stats(p,T=20.0,N=400):
        X,V=prep(p); Y,ok=integrate(np.concatenate([X.ravel(),V.ravel()]),m,T,N,1e-10,400000)
        if not ok: return None
        Xs=Y[:,:2*n].reshape(N,n,2); Icm=(m[None,:,None]*Xs**2).sum((1,2))
        R=np.sqrt(((Xs[:,iu[0],:]-Xs[:,iu[1],:])**2).sum(-1))
        return Icm.std()/Icm.mean(), np.sqrt(np.mean((R.std(0)/R.mean(0))**2)), R.min(), R.max()
    def obj(p,delta):
        s=stats(p)
        if s is None: return 10.0
        sI,sR,rmin,rmax=s; pen=0.0
        if rmax>4: pen+=(rmax-4)**2
        if rmin<0.15: pen+=100*(0.15-rmin)**2
        if sR<delta: pen+=100*(delta-sR)**2/delta**2
        return np.log10(sI+1e-16)+pen
    return prep,stats,obj
def search(m,nstart,delta,seed,label,budget):
    prep,stats,obj=make(m); rng=np.random.default_rng(seed); n=len(m); best=[]; t0=time.time(); done=0
    for s in range(nstart):
        if time.time()-t0>budget: break
        p0=np.concatenate([rng.normal(size=2*n),0.8*rng.normal(size=2*n)])
        res=minimize(obj,p0,args=(delta,),method='Nelder-Mead',options=dict(maxiter=1500,xatol=1e-8,fatol=1e-10,adaptive=True))
        res=minimize(obj,res.x,args=(delta,),method='Nelder-Mead',options=dict(maxiter=1500,xatol=1e-9,fatol=1e-11,adaptive=True))
        st=stats(res.x); done+=1
        if st is None: continue
        best.append((res.fun,)+st)
    best.sort()
    print('%s masses=%s  required shape variation >= %.2f  starts=%d  (%.0fs)'%(label,m,delta,done,time.time()-t0))
    for b in best[:4]: print('   obj=%.3f  std(I)/I=%.3e  shape-variation=%.3e  rmin=%.3f rmax=%.3f'%b)
    if best:
        a=np.array([b[1] for b in best if b[0]<5]); print('   over all starts: min std(I)/I = %.3e, median = %.3e'%(a.min(),np.median(a)))
    sys.stdout.flush()
if __name__=='__main__':
    B=float(sys.argv[1])
    for delta in (0.1,0.3):
        search([1.,1.,1.],400,delta,1,'n=3 (control: conjecture is a theorem)',B)
        search([1.,1.,1.,1.],400,delta,2,'n=4 equal',B)
        search([1.,2.,3.,4.],400,delta,3,'n=4 unequal',B)
