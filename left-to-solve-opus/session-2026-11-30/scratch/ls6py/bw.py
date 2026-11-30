import numpy as np, sys
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[1]))
def unpack(v,n):
    A=(v[:n*n]+1j*v[n*n:2*n*n]).reshape(n,n)
    B=(v[2*n*n:3*n*n]+1j*v[3*n*n:]).reshape(n,n)
    return A,B
def ratio(v,n,q):
    A,B=unpack(v,n)
    C=B@A-A@B; Cq=B@A-q*(A@B)
    num=np.real(np.trace(C.conj().T@Cq))
    den=np.real(np.trace(A.conj().T@A))*np.real(np.trace(B.conj().T@B))
    return num/den
def c(q): return ((1+q)+np.sqrt(2*(1+q*q)))/2
best={}
for n in [2,3,4,5]:
  for q in [-3,-1,-0.5,0,0.3,0.5,0.8,1,1.5,2,5]:
    bb=-1e9
    for trial in range(30):
        v0=rng.normal(size=4*n*n)
        res=minimize(lambda v:-ratio(v,n,q), v0, method='BFGS',options={'maxiter':2000,'gtol':1e-10})
        bb=max(bb,-res.fun)
    print(n,q,bb,c(q),bb-c(q),flush=True)
