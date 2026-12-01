import numpy as np
from common import *
rng=np.random.default_rng(1)
e1=e2=e3=e4=0
for t in range(2000):
    P=rng.normal(size=(3,2))
    l=rng.dirichlet([1,1,1]); x=l@P
    z=Phi(P,x); lam,r,u=geom(P,x)
    e1=max(e1,np.abs(gradV(P,z,x)).max()/np.abs(z/r**2).max())
    # numeric hessian by finite diff of 1/r potential
    V=lambda y: (z/np.linalg.norm(y[None,:]-P,axis=1)).sum()
    h=1e-4;H=np.zeros((2,2));E=np.eye(2)
    for i in range(2):
        for j in range(2):
            H[i,j]=(V(x+h*E[i]+h*E[j])-V(x+h*E[i]-h*E[j])-V(x-h*E[i]+h*E[j])+V(x-h*E[i]-h*E[j]))/(4*h*h)
    d,M=detM(P,x)
    Hc=3*M-np.eye(2)   # k=1 since zeta=lambda r^3
    e2=max(e2,np.abs(H-Hc).max()/max(1,np.abs(H).max()))
    s=lambda i,j:(u[i,0]*u[j,1]-u[i,1]*u[j,0])**2
    e3=max(e3,abs(d-(lam[0]*lam[1]*s(0,1)+lam[0]*lam[2]*s(0,2)+lam[1]*lam[2]*s(1,2))))
    m=mcomplex(P,x); e4=max(e4,abs(d-(1-abs(m)**2)/4))
print("grad err",e1,"hess err(fd)",e2,"detM formula err",e3,"complex form err",e4)
# equilibria outside triangle? Newton from random starts in the plane
out=0;tot=0
for t in range(300):
    P=tri(rng.uniform(0,.5),rng.uniform(.05,.85)); z=rng.dirichlet([1,1,1])
    found=[]
    for s in range(60):
        x=rng.uniform(-2,3,size=2)
        for it in range(60):
            g=gradV(P,z,x);H=hessV(P,z,x)
            try: dx=np.linalg.solve(H,g)
            except: break
            n=np.linalg.norm(dx)
            if n>0.3: dx*=0.3/n
            x=x-dx
            if n<1e-13: break
        if np.linalg.norm(gradV(P,z,x))<1e-9 and np.abs(x).max()<50 and not any(np.linalg.norm(x-f)<1e-6 for f in found):
            found.append(x)
    for f in found:
        tot+=1
        if bary(P,f).min()<=0: out+=1
print("equilibria found",tot,"outside open triangle",out)
# sides and vertices: detM near boundary
P=tri(.3,.6);mx=0
for t in range(20000):
    l=rng.dirichlet([1,1,1]); 
    i=rng.integers(3); l2=l*1e-3; l2[i]=0; l2[i]=1-l2.sum()   # near vertex i
    mx=max(mx,detM(P,l2@P)[0])
print("max detM within lambda_other<=1e-3 of a vertex:",mx)
# is D* nonempty: max of detM over triangle for assorted shapes
for (a,b) in [(.5,.866),(.5,.1),(.5,.01),(.1,.05),(0.0,.3),(.01,.01),(.3,.6),(0,1e-2)]:
    P=tri(a,b);best=0
    L=rng.dirichlet([1,1,1],size=40000)
    for l in L: best=max(best,detM(P,l@P)[0])
    print("shape",a,b,"max detM ~",round(best,5),"(2/9=0.22222)")
