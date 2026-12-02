# (c) numerical search: non-rigid solutions with nearly constant moment of inertia (planar), n=3 (control: theorem) and n=4.
import numpy as np, sys, time
from scipy.integrate import solve_ivp
from scipy.optimize import minimize
def make(m):
    n=len(m); m=np.array(m,float); M=m.sum(); iu=np.triu_indices(n,1)
    cnt=[0]
    def f(t,y):
        cnt[0]+=1
        if cnt[0]>40000: raise RuntimeError('too many steps')
        X=y[:2*n].reshape(n,2); V=y[2*n:]
        D=X[None,:,:]-X[:,None,:]; r2=(D**2).sum(-1)+np.eye(n); A=(m[None,:,None]*D/r2[:,:,None]**1.5).sum(1)
        return np.concatenate([V,A.ravel()])
    def prep(p):
        X=p[:2*n].reshape(n,2).copy(); V=p[2*n:].reshape(n,2).copy()
        X-=m@X/M; V-=m@V/M
        I=(m[:,None]*X**2).sum(); X/=np.sqrt(I)
        V-= ((m[:,None]*X*V).sum())*X          # Idot=0 (I=1)
        D=X[None,:,:]-X[:,None,:]; r=np.sqrt((D**2).sum(-1))[iu]; Uv=(m[iu[0]]*m[iu[1]]/r).sum(); Kv=0.5*(m[:,None]*V**2).sum()
        V*=np.sqrt(Uv/(2*Kv))                  # I''=0 (virial)
        return X,V
    def stats(p,T=5.0,N=200):
        X,V=prep(p); cnt[0]=0
        try: sol=solve_ivp(f,[0,T],np.concatenate([X.ravel(),V.ravel()]),method='DOP853',rtol=1e-8,atol=1e-10,t_eval=np.linspace(0,T,N),max_step=0.5)
        except Exception: return None
        if not sol.success or sol.y.shape[1]<N: return None
        Xs=sol.y[:2*n].T.reshape(N,n,2); Icm=(m[None,:,None]*Xs**2).sum((1,2))
        R=np.sqrt(((Xs[:,iu[0],:]-Xs[:,iu[1],:])**2).sum(-1))
        sI=Icm.std()/Icm.mean(); sR=np.sqrt(np.mean((R.std(0)/R.mean(0))**2))
        return sI,sR,R.min(),R.max(),R
    def obj(p,delta):
        s=stats(p)
        if s is None: return 10.0
        sI,sR,rmin,rmax,R=s
        pen=0.0
        if rmax>4: pen+= (rmax-4)**2
        if rmin<0.15: pen+=100*(0.15-rmin)**2
        if sR<delta: pen+=100*(delta-sR)**2/delta**2      # force genuinely non-rigid motion
        return np.log10(sI+1e-16)+pen
    return f,prep,stats,obj
def search(m,nstart,delta,seed,label,maxiter=200):
    f,prep,stats,obj=make(m); rng=np.random.default_rng(seed); n=len(m); best=[]
    t0=time.time()
    for s in range(nstart):
        p0=np.concatenate([rng.normal(size=2*n),0.8*rng.normal(size=2*n)])
        res=minimize(obj,p0,args=(delta,),method='Nelder-Mead',options=dict(maxiter=maxiter,xatol=1e-7,fatol=1e-9,adaptive=True))
        st=stats(res.x)
        if st is None: continue
        best.append((res.fun,st[0],st[1],st[2],st[3])); print('     start %d: obj=%.3f std(I)/I=%.3e shape-var=%.3e rmin=%.3f rmax=%.3f (%.0fs)'%(s,res.fun,st[0],st[1],st[2],st[3],time.time()-t0)); sys.stdout.flush()
    best.sort()
    print('%s  masses=%s  delta(min shape variation)=%.2f  starts=%d  (%.0fs)'%(label,m,delta,nstart,time.time()-t0))
    for b in best[:5]: print('   obj=%.3f  std(I)/I=%.3e  shape-variation=%.3e  rmin=%.3f rmax=%.3f'%b)
    sys.stdout.flush()
if __name__=='__main__':
    ns=int(sys.argv[1]) if len(sys.argv)>1 else 6
    for delta in (0.1,):
        search([1,1,1],ns,delta,1,'n=3 control')
        search([1,1,1,1],ns,delta,2,'n=4 equal')
        search([1,2,3,4],ns,delta,3,'n=4 unequal')
