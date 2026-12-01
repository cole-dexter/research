import sympy as sp, numpy as np, sys
sys.path.insert(0,'.')
from reduced import *
from scipy.integrate import solve_ivp
def nbody_rhs(m):
    n=len(m)
    def f(t,y):
        dim=len(y)//(2*n); X=y[:n*dim].reshape(n,dim); V=y[n*dim:].reshape(n,dim); A=np.zeros_like(X)
        for i in range(n):
            for j in range(n):
                if i!=j:
                    dx=X[j]-X[i]; A[i]+=m[j]*dx/np.linalg.norm(dx)**3
        return np.concatenate([V.ravel(),A.ravel()])
    return f
rng=np.random.default_rng(1)
for n,dim in [(3,2),(3,3),(4,2),(4,3),(4,5)]:
    mnum=list(rng.uniform(0.5,2,n)); S=setup(n,[sp.nsimplify(round(x,3)) for x in mnum]); mnum=[float(x) for x in S['m']]
    X=rng.normal(size=(n,dim)); V=rng.normal(size=(n,dim))*0.5
    M=sum(mnum); X-= (np.array(mnum)@X)/M; V-=(np.array(mnum)@V)/M
    f=nbody_rhs(mnum); y0=np.concatenate([X.ravel(),V.ravel()])
    # numerical time derivatives of the standard coords via finite difference of exact flow
    h=1e-4
    sol=solve_ivp(f,[-h,h],solve_ivp(f,[0,-h],y0,rtol=1e-13,atol=1e-14).y[:,-1],rtol=1e-13,atol=1e-14,t_eval=[-h,0,h])
    def cs(y): return coords_from_state(S,list(y[:n*dim].reshape(n,dim)),list(y[n*dim:].reshape(n,dim)))
    c0=cs(y0); cp=cs(sol.y[:,2]); cm=cs(sol.y[:,0])
    err=0
    for v,rh in S['rhs'].items():
        num=(cp[v]-cm[v])/(2*h); ex=float(rh.subs(c0)); err=max(err,abs(num-ex))
    # invariants
    Xc=X; I=sum(mnum[i]*X[i]@X[i] for i in range(n)); K=0.5*sum(mnum[i]*V[i]@V[i] for i in range(n))
    Lm=sum(mnum[i]*(np.outer(X[i],V[i])-np.outer(V[i],X[i])) for i in range(n)); L2=0.5*np.sum(Lm**2)
    print(n,dim,'max ODE err',err,'I',I-float(S['I'].subs(c0)),'K',K-float(S['K'].subs(c0)),'L2',L2-float(S['L2'].subs(c0)), 'Idot', 2*sum(mnum[i]*X[i]@V[i] for i in range(n))-float(S['Id'].subs(c0)))
