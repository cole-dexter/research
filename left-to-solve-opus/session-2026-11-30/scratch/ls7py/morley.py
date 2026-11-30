import numpy as np, itertools
from scipy.optimize import least_squares
rng=np.random.default_rng(0)
iu=[(i,j) for i in range(4) for j in range(i+1,4)]
def build(p):
    K=np.eye(4)
    for (i,j),v in zip(iu,p[:6]): K[i,j]=K[j,i]=v
    d=p[6:]
    return K,d
def resid(p):
    K,d=build(p)
    H=(3*K-K**3)/2
    M=4*np.diag(d**2)-np.outer(d,d)
    R=H-K@M@K
    return np.array([R[i,j] for i in range(4) for j in range(i,4)])
sols=[]
import time; T0=time.time()
for trial in range(100000):
    if time.time()-T0>500: break
    p0=np.concatenate([rng.uniform(1,2,6), rng.uniform(0.05,2,4)])
    r=least_squares(resid,p0,bounds=([1]*6+[1e-6]*4,[2]*6+[10]*4),xtol=1e-14,ftol=1e-14,gtol=1e-14)
    if np.max(np.abs(r.fun))<1e-11:
        K,d=build(r.x)
        if np.all(r.x[:6]>1+1e-9) and np.all(r.x[:6]<2-1e-9):
            S=np.linalg.solve(K,1/d)
            if np.all(S>1e-9) or np.all(S<-1e-9):
                sols.append(r.x)
print('solutions',len(sols))
def conclusion(K,tol=1e-7):
    for s in itertools.permutations(range(4)):
        a=K[s[0],s[2]]
        if abs(a-K[s[0],s[3]])<tol and abs(a-K[s[1],s[2]])<tol and abs(a-K[s[1],s[3]])<tol: return True
    return False
bad=[x for x in sols if not conclusion(build(x)[0])]
print('violating',len(bad))
for x in bad[:5]: print(np.round(x,8))
for x in sols[:5]: print('ok',np.round(x,6))
