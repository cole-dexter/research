# (b') full planar n-body Saari system, numerically: unknowns = complexified planar state modulo symmetries.
# n=3: 7 unknowns, eqs I=1,Idot=0,K=u/2,U=u,L=w,U'=U''=0.  n=4: 11 unknowns, same + U^(3..6)=0.
# U^(k) evaluated by truncated Taylor series of the (complexified) flow. Solve by Levenberg-Marquardt from random complex starts,
# then check Jacobian rank at solutions (isolated => generic zero-dimensionality with exactly this number of derivatives).
import numpy as np, sys, time
from scipy.optimize import least_squares
ORD=9
TL=1e9
def setord(k):
    global ORD
    ORD=k
def smul(a,b):
    # a,b: (..., ORD) series, truncated product
    out=np.zeros(np.broadcast(a,b).shape,complex)
    for k in range(ORD):
        out[...,k]=(a[...,:k+1]*b[...,k::-1][...,:k+1]).sum(-1) if k>0 else a[...,0]*b[...,0]
    return out
def smul(a,b):
    out=np.zeros(np.broadcast(a,b).shape,complex)
    for i in range(ORD):
        out[...,i:]+=a[...,i:i+1]*b[...,:ORD-i]
    return out
def spow(a,e):
    c=np.zeros(a.shape,complex); c[...,0]=a[...,0]**e
    for k in range(1,ORD):
        s=0
        for j in range(1,k+1): s=s+(e*j-(k-j))*a[...,j]*c[...,k-j]
        c[...,k]=s/(k*a[...,0])
    return c
def taylorU(m,Z,Zb,W,Wb):
    n=len(m); m=np.asarray(m,float); iu,ju=np.triu_indices(n,1)
    z=np.zeros((n,ORD),complex); zb=np.zeros((n,ORD),complex)
    z[:,0]=Z; zb[:,0]=Zb; z[:,1]=W; zb[:,1]=Wb
    fac=np.array([1.0/((k+1)*(k+2)) for k in range(ORD-2)])
    for it in range((ORD+1)//2):
        dz=z[ju]-z[iu]; dzb=zb[ju]-zb[iu]
        inv3=spow(smul(dz,dzb),-1.5); f=smul(dz,inv3); fb=smul(dzb,inv3)
        acc=np.zeros((n,ORD),complex); accb=np.zeros((n,ORD),complex)
        np.add.at(acc,iu,m[ju,None]*f); np.add.at(acc,ju,-m[iu,None]*f)
        np.add.at(accb,iu,m[ju,None]*fb); np.add.at(accb,ju,-m[iu,None]*fb)
        z[:,2:]=acc[:,:ORD-2]*fac; zb[:,2:]=accb[:,:ORD-2]*fac
    dz=z[ju]-z[iu]; dzb=zb[ju]-zb[iu]
    return ((m[iu]*m[ju])[:,None]*spow(smul(dz,dzb),-0.5)).sum(0)
def unpack(m,x):
    n=len(m); m=np.asarray(m,float); M=m.sum()
    # unknowns: z_2..z_{n-1} , zb_2..zb_{n-1} relative to body n?  Use: free coords for bodies 1..n-1, body n from c.o.m.; gauge z_1=zb_1
    k=0
    Z=np.zeros(n,complex); Zb=np.zeros(n,complex); W=np.zeros(n,complex); Wb=np.zeros(n,complex)
    Z[0]=Zb[0]=x[k]; k+=1
    for i in range(1,n-1): Z[i]=x[k]; Zb[i]=x[k+1]; k+=2
    for i in range(0,n-1): W[i]=x[k]; Wb[i]=x[k+1]; k+=2
    Z[n-1]=-(m[:-1]@Z[:-1])/m[-1]; Zb[n-1]=-(m[:-1]@Zb[:-1])/m[-1]; W[n-1]=-(m[:-1]@W[:-1])/m[-1]; Wb[n-1]=-(m[:-1]@Wb[:-1])/m[-1]
    return Z,Zb,W,Wb
def F(x,m,u,w,nd):
    Z,Zb,W,Wb=unpack(m,x); m_=np.asarray(m,float)
    I=(m_*Z*Zb).sum(); Id=(m_*(Z*Wb+Zb*W)).sum(); K=0.5*(m_*W*Wb).sum(); L=(m_*(Zb*W-Z*Wb)).sum()/(2j)
    U=taylorU(m,Z,Zb,W,Wb)
    return np.array([I-1,Id,K-u/2,U[0]-u,L-w]+[U[k] for k in range(1,nd+1)]), U
def run(m,u,w,nstart,seed,label,real=False):
    n=len(m); nun=1+2*(n-2)+2*(n-1); nd=nun-5; setord(nd+3)
    rng=np.random.default_rng(seed); sols=[]; t0=time.time(); nconv=0
    def res(v):
        x=v[:nun]+(0 if real else 1j*v[nun:]); f,_=F(x,m,u,w,nd); return np.concatenate([f.real,f.imag]) if not real else f.real
    for s in range(nstart):
        v0=rng.normal(size=nun if real else 2*nun)*0.8
        try: r=least_squares(res,v0,method='lm',xtol=1e-14,ftol=1e-14,max_nfev=1500)
        except Exception: continue
        if np.abs(r.fun).max()<1e-9:
            nconv+=1; x=r.x[:nun]+(0 if real else 1j*r.x[nun:])
            # complex Jacobian by finite differences
            J=np.zeros((nun,nun),complex); f0,U=F(x,m,u,w,nd)
            for k in range(nun):
                e=np.zeros(nun,complex); e[k]=1e-6; J[:,k]=(F(x+e,m,u,w,nd)[0]-F(x-e,m,u,w,nd)[0])/2e-6
            sv=np.linalg.svd(J,compute_uv=False)
            # invariant fingerprint: sorted squared distances
            Z,Zb,W,Wb=unpack(m,x); r2=sorted([ (Z[i]-Z[j])*(Zb[i]-Zb[j]) for i in range(n) for j in range(i+1,n)],key=lambda c:(round(c.real,6),round(c.imag,6)))
            sols.append((x,sv[-1]/sv[0],abs(U[nd+1]),abs(U[nd+2]),np.array(r2)))
        if time.time()-t0>TL: nstart=s+1; break
    # dedupe
    uniq=[]
    for s_ in sols:
        if not any(np.allclose(s_[4],t[4],atol=1e-6) for t in uniq): uniq.append(s_)
    print('%s n=%d masses=%s u=%.3f w=%.3f: unknowns=%d eqs=%d (U derivatives 1..%d); starts=%d converged=%d distinct=%d  (%.0fs)'%(label,n,m,u,w,nun,nun,nd,nstart,nconv,len(uniq),time.time()-t0))
    if uniq:
        cs=np.array([s_[1] for s_ in uniq]); nx=np.array([s_[2] for s_ in uniq])
        print('    Jacobian smallest/largest singular value: min %.2e median %.2e  (all >1e-8 => isolated solutions)'%(cs.min(),np.median(cs)))
        print('    |next Taylor coeff of U| at solutions: min %.2e median %.2e (nonzero => not constant-U trajectories)'%(nx.min(),np.median(nx)))
        nreal=sum(1 for s_ in uniq if np.abs(np.imag(s_[4])).max()<1e-7 and np.real(s_[4]).min()>0)
        print('    solutions with all r_ij^2 real positive: %d'%nreal)
    sys.stdout.flush()
if __name__=='__main__':
    ns=int(sys.argv[1]) if len(sys.argv)>1 else 40
    TL=float(sys.argv[3]) if len(sys.argv)>3 else 1e9
    if sys.argv[2]=='3': run([1,1,1],3.5,0.9,ns,1,'complex')
    if sys.argv[2]=='4': run([1,1,1,1],7.0,1.3,ns,2,'complex')
    if sys.argv[2]=='4u': run([1,2,3,4],30.0,3.1,ns,3,'complex')
