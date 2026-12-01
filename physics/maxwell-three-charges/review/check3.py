import numpy as np
from common import *
from scipy.optimize import fsolve
rng=np.random.default_rng(2)
def equilibria(P,z,nstart=400,box=None):
    found=[]
    for s in range(nstart):
        if s<nstart//2: x=rng.dirichlet([1,1,1])@P
        else: x=rng.uniform(-3,4,size=2)
        x,info,ier,msg=fsolve(lambda y:gradV(P,z,y),x,fprime=lambda y:hessV(P,z,y),full_output=True,xtol=1e-13)
        if ier==1 and np.linalg.norm(gradV(P,z,x))<1e-9*z.sum() and np.abs(x).max()<30 and np.linalg.norm(x[None]-P,axis=1).min()>1e-6:
            if not any(np.linalg.norm(x-f)<1e-6 for f in found): found.append(x)
    return found
bad=0;outs=0;hist={}
for t in range(400):
    P=tri(rng.uniform(0,.5),rng.uniform(.05,.85))
    if t%2==0:
        z=rng.dirichlet([1,1,1])
    else: # bias: pick charge from a point of D*
        while True:
            x=rng.dirichlet([1,1,1])@P
            if detM(P,x)[0]>2/9: break
        z=Phi(P,x); z/=z.sum()
    F=equilibria(P,z)
    m0=sum(1 for f in F if np.linalg.eigvalsh(hessV(P,z,f)).min()>0)
    inD=sum(1 for f in F if detM(P,f)[0]>2/9)
    outs+=sum(1 for f in F if bary(P,f).min()<=0)
    hist[(len(F),m0)]=hist.get((len(F),m0),0)+1
    if len(F)!=2*m0+2 or inD!=m0: bad+=1
print("(total,minima) histogram",hist,"violations of N=2m0+2 or m0=#D*:",bad,"outside T:",outs)
