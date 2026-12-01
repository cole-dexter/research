import numpy as np, scipy.linalg as sla, scipy.optimize as so, mpmath as mp
from pipe import *

print("== E3: scaled long-wave curve sigma(k)=Re*max Re(lambda), k=alpha*Re, at Re=1e5 (eps=1/Re^2 ~ 0)")
Re=1e5
for n in [0,1,2,3,5]:
    out=[]
    for k in [1e-3,1,10,20,30,40,50,60,80,100,200,1e3,1e4]:
        N=int(60+2.6*k**(1/3)); N+=(N+1)%2
        out.append(f"{Re*lead(Re,k/Re,n,N)[0].real:.3f}")
    print(f"n={n}:", " ".join(out))
f=lambda k: -Re*lead(Re,k/Re,1,81)[0].real
r=so.minimize_scalar(f,bounds=(20,90),method='bounded',options={'xatol':1e-3})
print(f"n=1 maximiser: k*={r.x:.3f}, sigma*={-r.fun:.5f}  (alpha=0 limit: -j_11^2={-float(mp.besseljzero(1,1))**2:.5f}; n=0 zero-flux: -{float(mp.findroot(lambda x: mp.besselj(2,x),5.1))**2:.4f}; alpha=0 flux mode -j_01^2={-float(mp.besseljzero(0,1))**2:.4f})")
for Re2 in [100,300,1000,1e4,1e6]:
    r2=so.minimize_scalar(lambda k: -Re2*lead(Re2,k/Re2,1,81)[0].real,bounds=(20,90),method='bounded',options={'xatol':1e-3})
    print(f"   Re={Re2:g}: k*={r2.x:.2f} alpha*={r2.x/Re2:.3e} sup growth={r2.fun/-Re2:.6e} = {-r2.fun:.4f}/Re")

print("== Energy stability check (Joseph-Carmi Re_E=81.49, n=1, alpha~1.07)")
def energy_mu(Re, al, n, N=61):
    r, DD = half(N); h=len(r)
    pz = 1 if n%2==0 else -1; pr=-pz
    D1r,D2r=DD[pr]; D1z,D2z=DD[pz]
    I=np.eye(h); R1=np.diag(1/r); R2=np.diag(1/r**2); Up=np.diag(-2*r); Z=np.zeros((h,h))
    Lr=D2r+R1@D1r-n*n*R2-al*al*I; Lz=D2z+R1@D1z-n*n*R2-al*al*I
    A=np.block([[(Lr-R2)/Re,-2j*n*R2/Re,-Up/2,-D1z],[2j*n*R2/Re,(Lr-R2)/Re,Z,-1j*n*R1],[-Up/2,Z,Lz/Re,-1j*al*I],[D1r+R1,1j*n*R1,1j*al*I,Z]]).astype(complex)
    B=np.zeros((4*h,4*h),complex); B[:3*h,:3*h]=np.eye(3*h)
    for k in range(3): A[k*h,:]=0; A[k*h,k*h]=1; B[k*h,:]=0
    w=sla.eig(A,B,right=False); w=w[np.isfinite(w)]; w=w[np.abs(w)<1e3]
    return w.real.max()
def ReE(al,n): return so.brentq(lambda Re: energy_mu(Re,al,n),20,5000)
for n in [0,1,2,3]:
    rr=so.minimize_scalar(lambda a: ReE(a,n),bounds=(0.05,4),method='bounded',options={'xatol':1e-3})
    print(f"  n={n}: Re_E={rr.fun:.3f} at alpha={rr.x:.3f}")

print("== E5: cancellation in the Taylor series about r=0 (model: -nu(U''+U'/r-(n^2/r^2+l^2)U)+i l(lam-r^2)U=0, U=r^n sum c_j r^2j)")
mp.mp.dps=400
def series(k,n,lam,l=1.0):
    # nu*[ (n+2j)^2 - n^2 ] c_j = nu l^2 c_{j-1} + i l lam c_{j-1} - i l c_{j-2};  k = l/nu
    nu=mp.mpf(l)/k; c=[mp.mpc(1)]; s=c[0]; mx=abs(c[0]); j=0
    while True:
        j+=1
        t=(nu*l*l+1j*l*lam)*c[j-1]-(1j*l*c[j-2] if j>=2 else 0)
        cj=t/(nu*((n+2*j)**2-n*n)); c.append(cj); s+=cj; mx=max(mx,abs(cj))
        if j>20 and abs(cj)<mp.mpf(10)**(-380)*mx: break
    return j, float(mp.log(mx/abs(s),2)), float(mp.log(mx,2))
for k in [1e2,1e3,1e4,1e5,1e6,1e7]:
    for lam in [0.5, 1.0]:
        try:
            J,canc,big=series(k,1,lam)
            print(f"  k=alpha*Re={k:g} lam={lam}: terms to converge={J}, log2(max term)={big:.0f}, cancellation bits={canc:.0f}   [sqrt(k)={k**.5:.0f}]")
        except Exception as e: print(k,lam,'fail',e)
