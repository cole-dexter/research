import numpy as np, sys
from common import *
from scipy.optimize import brentq, minimize
def sigma(P,n=720):
    # centre: point with m=0 (max of detM); star-shaped param about it
    f=lambda l: -detM(P,np.array([l[0],l[1],1-l[0]-l[1]])@P)[0]
    best=None
    for s in [(1/3,1/3),(.2,.2),(.6,.2),(.2,.6)]:
        r=minimize(f,s,method='Nelder-Mead',options={'xatol':1e-12,'fatol':1e-15})
        if best is None or r.fun<best.fun: best=r
    c=np.array([best.x[0],best.x[1],1-best.x.sum()])@P
    pts=[];star=True
    for a in np.arange(n)*2*np.pi/n:
        d=np.array([np.cos(a),np.sin(a)])
        g=lambda t: abs(mcomplex(P,c+t*d))**2-1/9
        # find exit of triangle
        ts=np.linspace(0,2,4001)[1:]; vals=[]; roots=[]
        prev=g(0);tp=0
        for t in ts:
            x=c+t*d
            if bary(P,x).min()<=1e-9: break
            v=g(t)
            if prev*v<0: roots.append(brentq(g,tp,t,xtol=1e-15))
            prev=v;tp=t
        if len(roots)!=1: star=False
        pts.append(c+roots[0]*d)
    return c,np.array(pts),star
def kern(P,x):
    m=mcomplex(P,x); return m
def run(a,b,n=720):
    P=tri(a,b); c,X,star=sigma(P,n)
    m=np.array([mcomplex(P,x) for x in X])
    wind=np.round(np.sum(np.angle(np.roll(m,-1)/m))/(2*np.pi))
    # continuous kernel angle psi: e^{2i psi}=-m/|m|
    arg=np.unwrap(np.angle(-m)); psi=arg/2
    k=np.stack([np.cos(psi),np.sin(psi)],1)
    L=np.zeros((n,3));Z=np.zeros((n,3));kerr=0
    for i,x in enumerate(X):
        l,r,u=geom(P,x); L[i]=(u@k[i])/r**2; z=l*r**3; Z[i]=z/z.sum()
        H=hessV(P,l*r**3,x); kerr=max(kerr,np.linalg.norm(H@k[i])/np.linalg.norm(H))
    dZ=(np.roll(Z,-1,0)-np.roll(Z,1,0))/2   # central difference along Sigma
    e0=np.abs((L*Z).sum(1)).max()/np.abs(L).max()
    # tangent test: angle between L and the true tangent line (cross product Z x dZ), away from cusps
    T=np.cross(Z,dZ); nT=np.linalg.norm(T,axis=1)
    cosang=np.abs((T*L).sum(1))/(nT*np.linalg.norm(L,axis=1))
    speed=np.linalg.norm(dZ,axis=1)
    good=speed>0.05*speed.max()
    e1=(1-cosang[good]).max()
    # cusp function q = k.grad|m|^2 (numerical gradient)
    q=np.zeros(n)
    for i,x in enumerate(X):
        h=1e-6;g=np.array([(abs(mcomplex(P,x+h*e))**2-abs(mcomplex(P,x-h*e))**2)/(2*h) for e in np.eye(2)])
        q[i]=k[i]@g
    flip=-1 if int(wind)%2 else 1   # k(end)= flip*k(start)
    sc=int((q[1:]*q[:-1]<0).sum())+int(flip*q[0]*q[-1]<0)
    # cusps from speed minima of caustic directly
    sm=int(((speed<np.roll(speed,1))&(speed<=np.roll(speed,-1))&(speed<0.02*speed.max())).sum())
    # B2: N=det(L,L',l) with l=(1,1,1); L' needs continuous L (cut at index 0 handled by sign flip)
    Lc=L.copy(); dL=np.zeros_like(L)
    dL[1:-1]=(Lc[2:]-Lc[:-2])/2; dL[0]=(Lc[1]-flip*Lc[-1])/2; dL[-1]=(flip*Lc[0]-Lc[-2])/2
    Nn=np.array([np.linalg.det(np.array([L[i],dL[i],[1,1,1.]])) for i in range(n)])
    Nn/=np.linalg.norm(L,axis=1)**2
    # tangent-direction rotation in affine chart sum zeta=1: direction = L x (1,1,1); total rotation of that line direction
    D=np.cross(L,np.ones(3)); # vector in plane sum=0
    e1v=np.array([1,-1,0])/np.sqrt(2);e2v=np.array([1,1,-2])/np.sqrt(6)
    ang=np.unwrap(np.arctan2(D@e2v,D@e1v))
    last=np.arctan2(flip*D[0]@e2v,flip*D[0]@e1v); 
    tot=ang[-1]-ang[0]; tot+= ((last-ang[-1]+np.pi)%(2*np.pi)-np.pi)
    # inflection: det(Z,Z',Z'') sign changes away from cusps
    ddZ=np.roll(Z,-1,0)-2*Z+np.roll(Z,1,0)
    W=np.array([np.linalg.det(np.array([Z[i],dZ[i],ddZ[i]])) for i in range(n)])/speed**3
    # self intersection of caustic polygon (in 2D chart)
    from tricusp_si import selfint
    C2=np.stack([Z@e1v,Z@e2v],1)
    print(f"shape a={a} b={b}: star-shaped={star} wind(m)={int(wind)} kernel resid={kerr:.1e} max|L.zeta|={e0:.1e} "
          f"max(1-|cos(L,tangent)|) off-cusp={e1:.1e}\n   sign changes of q={sc} speed-minima(cusps)={sm} "
          f"N sign: min={Nn.min():.3e} max={Nn.max():.3e} total tangent rotation/pi={tot/np.pi:.4f} self-int={selfint(C2)}")
    return P,X,Z,L
if __name__=="__main__":
    for (a,b) in [(.5,.866),(.3,.6),(.5,.25),(.1,.4),(.5,.05),(.05,.1),(0.0,.9),(.45,.02)]:
        run(a,b)
