"""Heuristic count of contour cells for an argument-principle certificate:
T(Re,alpha,n) = int over the a-priori contour of |d log D/ds| |ds| ~ sum_j 1/(s-lam_j)  (D = spectral determinant),
and parameter-cell estimate  N ~ sum_n int dalpha T / m(alpha),  m = margin = -max Re(lambda)."""
import numpy as np, sys
from pipe import *
def T_and_m(Re, al, n):
    N=int(60+2.6*(al*Re)**(1/3)); N+=(N+1)%2
    w=prim(Re,al,n,N); w=w[w.real>-3*(1+al)]          # eigenvalues near the axis
    m=-w.real.max()
    y=np.linspace(-al-1,1,20001); s=1j*y
    g=np.abs((1/(s[:,None]-w[None,:])).sum(axis=1))
    return np.trapezoid(g,y), m, np.trapezoid(1/np.abs(s[:,None]-w[None,:]).min(axis=1),y)
for Re in [2000,1e4]:
    tot=0; tot2=0
    for n in [0,1,2,3,5,8,12,20,30]:
        if n*n>Re+1: break
        als=np.geomspace(1/Re, np.sqrt(Re+1), 22)
        v=[T_and_m(Re,a,n) for a in als]
        T=np.array([x[0] for x in v]); m=np.array([x[1] for x in v]); T2=np.array([x[2] for x in v])
        I=np.trapezoid(T/m*als,np.log(als)); I2=np.trapezoid(T2/m*als,np.log(als))
        print(f"Re={Re:g} n={n}: min margin={m.min():.3e}, max T={T.max():.0f}, int dalpha T/m = {I:.3e} (nearest-eig variant {I2:.3e})",flush=True)
        tot+=I; tot2+=I2
    print(f"Re={Re:g}: sum over sampled n (not all n) of (s,alpha)-cells ~ {tot:.2e} / {tot2:.2e}")
