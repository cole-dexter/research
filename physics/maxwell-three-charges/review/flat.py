import numpy as np
from common import *
from tricusp_si import selfint
rng=np.random.default_rng(5)
def Phi0(xi,eta):
    return np.array([xi*(2-3*eta)/(1-eta), eta*(xi**2+(1-eta)**2)**1.5/(1-eta)])
def inD0(xi,eta): return xi**2<(1-eta)**2*(9*eta*(1-eta)/2-1)
for a in [0.2,0.5]:
    for b in [1e-3,1e-4]:
        P=tri(a,b); mis=0;near=0;eP=0;n=0
        for t in range(20000):
            xi=rng.uniform(-.6,.6);eta=rng.uniform(.02,.98)
            x=np.array([a+b*xi,b*eta])
            if bary(P,x).min()<=0: continue
            n+=1
            d=detM(P,x)[0]-2/9; d0=(1-eta)**2*(9*eta*(1-eta)/2-1)-xi**2
            if (d>0)!=(d0>0):
                mis+=1; near=max(near,abs(d0))
            z=Phi(P,x)
            c1=(z[0]/z[1]*(1-a)**2/a**2-1)*a*(1-a)/b
            c2=z[2]/z[0]*(1-a)*a**3/b**3
            p0=Phi0(xi,eta)
            eP=max(eP,abs(c1-p0[0]),abs(c2-p0[1])/max(1,p0[1]))
        # is D* confined near p3? sample whole triangle
        far=0
        for l in rng.dirichlet([1,1,1],size=200000):
            x=l@P
            if np.linalg.norm(x-P[2])>5*b and detM(P,x)[0]>2/9: far+=1
        # also points concentrated near base and near p1,p2
        print(f"a={a} b={b}: samples {n}, region mismatches {mis} (max |margin| at mismatch {near:.1e}), max |Phi-Phi0| (scaled) {eP:.2e}, D* points farther than 5b from p3: {far}")
# saddle model equivalence: F=(x-c1)^2-(y-c2)^2/2+1/r ; equilibrium map E(X,Y)=(X(1-1/(2R^3)),Y(1+1/R^3))
err=0;errH=0
for t in range(20000):
    xi=rng.uniform(-1,1);eta=rng.uniform(.02,.98)
    p0=Phi0(xi,eta); tt=p0[1]**(1/3)
    X,Y=xi/tt,(eta-1)/tt; R=np.hypot(X,Y)
    c1,c2=X*(1-1/(2*R**3)),Y*(1+1/R**3)
    err=max(err,abs(c2+1/tt),abs(2*c1/abs(c2)-p0[0]))
    # minimum region agreement: Hess F = diag(2,-1)+ (3xx^T-I)/R^5...
    H=np.array([[2,0],[0,-1.]])+(3*np.outer([X,Y],[X,Y])/R**5-np.eye(2)/R**3)
    if (np.linalg.eigvalsh(H).min()>0)!=inD0(xi,eta): errH+=1
print("saddle model: max err of  Phi0 = (2 c1/|c2|, |c2|^-3) with (X,Y)=(xi,eta-1)/t, t^3=Phi0_2 :",err," minimum-region mismatches:",errH)
# caustic of flat model in both coordinate systems: cusps / inflections
n=4000
th=np.arange(n)*2*np.pi/n
from scipy.optimize import brentq
c=np.array([0,.5]); pts=[]
for a_ in th:
    d=np.array([np.cos(a_),np.sin(a_)])
    g=lambda s:(1-(c[1]+s*d[1]))**2*(9*(c[1]+s*d[1])*(1-(c[1]+s*d[1]))/2-1)-(c[0]+s*d[0])**2
    pts.append(c+brentq(g,0,1.0)*d)
pts=np.array(pts)
Z0=np.array([Phi0(*p) for p in pts])
tt=Z0[:,1]**(1/3); Xm=pts[:,0]/tt;Ym=(pts[:,1]-1)/tt;Rm=np.hypot(Xm,Ym)
Zc=np.stack([Xm*(1-1/(2*Rm**3)),Ym*(1+1/Rm**3)],1)
for name,Z in [("Phi0 (charge/affine) coords",Z0),("saddle-model (c1,c2) coords",Zc)]:
    d1=(np.roll(Z,-1,0)-np.roll(Z,1,0))/2; d2=np.roll(Z,-1,0)-2*Z+np.roll(Z,1,0)
    sp=np.linalg.norm(d1,axis=1); kap=(d1[:,0]*d2[:,1]-d1[:,1]*d2[:,0])/sp**3
    cusp=np.nonzero((sp<np.roll(sp,1))&(sp<=np.roll(sp,-1))&(sp<0.02*sp.max()))[0]
    mask=np.ones(n,bool)
    for cidx in cusp: mask[(np.arange(n)-cidx)%n<25]=False; mask[(cidx-np.arange(n))%n<25]=False
    # curvature sign: across a cusp curvature sign flips in arclength param by s; use sign of kap per arc
    arcs=[];idx=np.nonzero(mask)[0]
    signs=np.sign(kap[mask]); 
    # count sign changes inside arcs (not across cusp gaps)
    brk=np.nonzero(np.diff(idx)>1)[0]
    ch=int(sum((signs[i]*signs[i+1]<0) and (i not in brk) for i in range(len(signs)-1)))
    ang=np.unwrap(2*np.arctan2(d1[:,1],d1[:,0]))/2
    print(name,": cusps",len(cusp),"inflections (curvature sign changes within arcs)",ch,"self-int",selfint(Z),"min|kappa| off cusp %.3e"%np.abs(kap[mask]).min())
