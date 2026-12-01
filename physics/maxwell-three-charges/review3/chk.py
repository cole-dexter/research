import numpy as np
rng=np.random.default_rng(1)
# 1 cross identity
L,Lp=rng.normal(size=3),rng.normal(size=3); l=np.ones(3)
lhs=np.cross(np.cross(L,l),np.cross(Lp,l)); d=np.linalg.det(np.array([L,l,Lp]))
print("cross: lhs/l",lhs, "det(L,l,L')",d, "(LxL').l",np.cross(L,Lp)@l)
# 2 local formulas
def cr(a,b): return a[0]*b[1]-a[1]*b[0]
g1,g2=2.0,2.3; ang=[0,g1,g1+g2]; u=[np.array([np.cos(a),np.sin(a)]) for a in ang]
lam=np.array([.2,.5,.3]); s=np.array([cr(u[1],u[2]),cr(u[2],u[0]),cr(u[0],u[1])])
N=sum(lam[i]*s[(i+1)%3]*s[(i+2)%3] for i in range(3)); gam=N/np.prod(s); r=gam*s/lam
p=[-r[i]*u[i] for i in range(3)]
def bary(x):
    A=np.array([[p[0][0],p[1][0],p[2][0]],[p[0][1],p[1][1],p[2][1]],[1,1,1]]);return np.linalg.solve(A,[x[0],x[1],1])
v=np.array([1e-3,-2e-3]); b=bary(v)
for i in range(3):
    j,k=(i+1)%3,(i+2)%3
    om=(lam[k]*s[j]*u[j]-lam[j]*s[k]*u[k])/N
    print("lam",b[i],lam[i]*(1+cr(om,v)), "kappa",1/r[i],lam[i]*s[j]*s[k]/N)
# 3 trace S for triangle
def setup(P):
    P=[np.array(q,float) for q in P]
    A=np.array([[P[0][0],P[1][0],P[2][0]],[P[0][1],P[1][1],P[2][1]],[1,1,1]]);Ai=np.linalg.inv(A)
    def data(x):
        lam=Ai@np.array([x[0],x[1],1]); d=[x-q for q in P]; r=np.array([np.hypot(*q) for q in d])
        uc=np.array([complex(*q) for q in d])/r
        return lam,r,uc
    def m(x):
        lam,r,uc=data(x); return (lam*uc**2).sum()
    def G(x): return abs(m(x))**2-1/9
    def zeta(x):
        lam,r,uc=data(x); return lam*r**3
    return P,data,m,G,zeta
def analyse(P,n=4000):
    P,data,m,G,zeta=setup(P)
    cen=sum(P)/3  # may not be in D*, find min of |m|
    from scipy.optimize import minimize, brentq
    cen=minimize(lambda x:abs(m(x))**2,cen,method='Nelder-Mead',options={'xatol':1e-12,'fatol':1e-14}).x
    pts=[]
    for t in np.linspace(0,2*np.pi,n,endpoint=False):
        e=np.array([np.cos(t),np.sin(t)])
        # find max rho inside T
        hi=1e-6
        while data(cen+hi*1.05*e)[0].min()>1e-9 and G(cen+hi*e)<0: hi*=1.05
        pts.append(cen+brentq(lambda rr:G(cen+rr*e),0,hi,xtol=1e-14)*e)
    pts=np.array(pts); h=1e-6
    gr=np.array([[(G(x+[h,0])-G(x-[h,0]))/(2*h),(G(x+[0,h])-G(x-[0,h]))/(2*h)] for x in pts])
    tau=-gr[:,1]+1j*gr[:,0]
    mm=np.array([m(x) for x in pts])
    def wind(z): return np.angle(np.roll(z,-1)/z).sum()
    kk2=-mm  # k^2
    Z=np.array([zeta(x) for x in pts]); Zc=Z/Z.sum(1)[:,None]
    # L via k
    kang=np.unwrap(np.angle(kk2))/2; k=np.exp(1j*kang)
    Ls=[]
    for x,kc in zip(pts,k):
        lam,r,uc=data(x); Ls.append((kc.conjugate()*uc).real/r**2)
    Ls=np.array(Ls)
    nrm=(Ls[:,0]-Ls[:,2])+1j*(Ls[:,1]-Ls[:,2])
    print(" wind tau/pi",wind(tau)/np.pi," k/pi",wind(kk2)/2/np.pi," tangent/pi",wind(nrm**2)/2/np.pi)
    th=np.angle(tau**2/kk2)  # 2*vartheta
    thu=np.unwrap(th)/2
    q=np.sin(thu); zc=np.where(np.sign(q)!=np.sign(np.roll(q,-1)))[0]
    print(" zeros of q:",len(zc)," dtheta at zeros>0:",[(np.roll(thu,-1)-thu)[i]>0 for i in zc], "total/pi",(thu[-1]-thu[0])/np.pi)
    dn=np.angle(np.roll(nrm**2,-1)/nrm**2); print(" tangent dir monotone:",(dn<0).all() or (dn>0).all(), dn.min(),dn.max())
    # L.zeta=0 check
    print(" max|L.zeta|/|L||zeta|",np.abs((Ls*Z).sum(1)/np.linalg.norm(Ls,axis=1)/np.linalg.norm(Z,axis=1)).max())
    # self-intersection crude: min distance between non-neighbouring caustic points
    C=Zc[:,:2]; 
    return pts
print("equilateral");analyse([(0,0),(1,0),(.5,np.sqrt(3)/2)])
print("scalene");analyse([(0,0),(1,0),(.2,.35)])
print("thin");analyse([(0,0),(1,0),(.45,.03)],n=6000)
