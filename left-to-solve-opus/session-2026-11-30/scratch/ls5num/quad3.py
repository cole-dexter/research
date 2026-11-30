import numpy as np
from scipy.optimize import minimize
C={17:[[[0.0, -0.5, 0.5], [-0.5, -2.0, -2.0], [0.5, -2.0, -1.0]], [[1.0, 1.0, -1.0], [1.0, 0.0, 1.0], [-1.0, 1.0, -1.0]], [[-1.0, -0.5, 0.0], [-0.5, -2.0, -1.0], [0.0, -1.0, 2.0]]],
   29:[[[-2.0, 2.0, 0.0], [2.0, 0.0, 0.0], [0.0, 0.0, -2.0]], [[2.0, 2.0, -1.5], [2.0, 0.0, -0.5], [-1.5, -0.5, 0.0]], [[0.0, 0.0, -0.5], [0.0, 0.0, -0.5], [-0.5, -0.5, 2.0]]]}
rng=np.random.default_rng(0)
def build(S):
    A=np.zeros((3,4,4))
    A[0,0,1]=A[0,1,0]=0.5; A[1,0,2]=A[1,2,0]=0.5
    for k in range(3): A[k,1:,1:]+=np.array(S[k])
    return A
def mval(A,y,starts=40):
    Q=lambda x: np.einsum('kij,i,j->k',A,x,x)
    best=np.inf
    for s in range(starts):
        x0=rng.normal(size=4)*rng.uniform(0.3,5)
        r=minimize(lambda x: x@x, x0, jac=lambda x:2*x, constraints=[{'type':'eq','fun':lambda x: Q(x)-y,'jac':lambda x: 2*np.einsum('kij,j->ki',A,x)}],method='SLSQP',options={'maxiter':300,'ftol':1e-12})
        if r.success and np.linalg.norm(Q(r.x)-y)<1e-7: best=min(best,r.fun)
    return best
def fib(k):
    i=np.arange(k)+0.5; phi=np.arccos(1-2*i/k); th=np.pi*(1+5**0.5)*i
    return np.stack([np.cos(th)*np.sin(phi),np.sin(th)*np.sin(phi),np.cos(phi)],1)
for key,S in C.items():
    A=build(S)
    U=fib(300)
    ms=np.array([mval(A,u,15) for u in U])
    order=np.argsort(-ms)
    print(key,"top m:",[(round(ms[i],2),np.round(U[i],3).tolist()) for i in order[:5]], "infeasible:",np.isinf(ms).sum(),flush=True)
