import sympy as sp, numpy as np, sys, time, pickle
sys.path.insert(0,'.')
from reduced import *
S=setup(3)
m=S['m']; U=S['U']
ders=[U]; t0=time.time()
for k in range(1,5):
    ders.append(sp.together(ddt(ders[-1],S)))
    num,den=sp.fraction(sp.cancel(ders[-1]))
    P=sp.Poly(sp.expand(num),*(list(S['r'].values())+list(S['g'].values())+list(S['d'].values())+list(S['rho'].values())))
    print('n=3 general masses: U^(%d): numerator terms (in r,g,d,rho; coeffs poly in m) %d, total degree %d, denominator %s, time %.1fs'%(k,len(P.terms()),P.total_degree(),sp.factor(den),time.time()-t0)); sys.stdout.flush()
pickle.dump(ders,open('n3_ders.pkl','wb'))
# Lagrange-Jacobi check: I''=4K-2U
Idd=sp.simplify(ddt(S['Id'],S)-(4*S['K']-2*S['U'])); print('Lagrange-Jacobi residual I\'\'-(4K-2U) =',Idd)
print('d/dt(K-U) =',sp.simplify(ddt(S['K']-S['U'],S)),'; d/dt L2 =',sp.simplify(ddt(S['L2'],S)))
# relative equilibria
mn=[1.0,2.0,3.5]; M=sum(mn)
def evalall(X,V,label):
    X=np.array(X,float); V=np.array(V,float)
    c=coords_from_state(S,list(X),list(V)); c.update({m[i]:mn[i] for i in range(3)})
    print(label,' Idot=%.2e'%float(S['Id'].subs(c)),' I\'\'=%.2e'%float((4*S['K']-2*S['U']).subs(c)),' U^(1..4)=',['%.3e'%float(d.subs(c)) for d in ders[1:]])
J=np.array([[0,-1],[1,0]])
# Lagrange equilateral, side 1, omega^2=M
X=np.array([[0,0],[1,0],[0.5,np.sqrt(3)/2]]); X=X-(np.array(mn)@X)/M; w=np.sqrt(M)
evalall(X,(w*(J@X.T)).T,'Lagrange RE:')
# Euler collinear: solve for central config x1=0<x2=1<x3=1+s numerically
from scipy.optimize import brentq
def cc(s):
    x=np.array([0,1,1+s]); x=x-(np.array(mn)@x)/M
    a=[sum(mn[j]*(x[j]-x[i])/abs(x[j]-x[i])**3 for j in range(3) if j!=i) for i in range(3)]
    return a[0]/x[0]-a[1]/x[1] if abs(x[1])>1e-9 else a[0]/x[0]-a[2]/x[2]
s=brentq(lambda s: (lambda x,a: a[0]*x[2]-a[2]*x[0])(*( (lambda x:(x,[sum(mn[j]*(x[j]-x[i])/abs(x[j]-x[i])**3 for j in range(3) if j!=i) for i in range(3)]))(np.array([0,1,1+s])-(np.array(mn)@np.array([0,1,1+s]))/M))),0.1,10)
x=np.array([0,1,1+s]); x=x-(np.array(mn)@x)/M
a=[sum(mn[j]*(x[j]-x[i])/abs(x[j]-x[i])**3 for j in range(3) if j!=i) for i in range(3)]
lam=-a[0]/x[0]; X=np.stack([x,0*x],1); evalall(X,(np.sqrt(lam)*(J@X.T)).T,'Euler RE (s=%.4f):'%s)
# non-RE with Idot=0 and I''=0: isosceles-ish triangle, scale velocity
rng=np.random.default_rng(0); X=rng.normal(size=(3,2)); X-= (np.array(mn)@X)/M
V=rng.normal(size=(3,2)); V-=(np.array(mn)@V)/M
# remove radial component to get Idot=0, then scale so 2K=U
V=V-(sum(mn[i]*X[i]@V[i] for i in range(3))/sum(mn[i]*X[i]@X[i] for i in range(3)))*X
Uv=sum(mn[i]*mn[j]/np.linalg.norm(X[i]-X[j]) for i in range(3) for j in range(i+1,3)); Kv=0.5*sum(mn[i]*V[i]@V[i] for i in range(3)); V*=np.sqrt(Uv/(2*Kv))
evalall(X,V,'generic state with Idot=I\'\'=0:')
