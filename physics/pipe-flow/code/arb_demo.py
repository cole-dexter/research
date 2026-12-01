"""Rigorous-arithmetic demo (python-flint/Arb): regular solution at r=1 of the CWZ model equation
 -nu*(U''+U'/r-(n^2/r^2+l^2)U) + i*l*(lam-r^2)*U = 0,  U = r^n * sum_j c_j r^(2j)   (entire in r),
 evaluated with lam = ball of radius rad.  (Series truncated at J terms: tail is NOT bounded here -- demo of
 ball inflation only.)  Shows how small a parameter box must be for naive ball arithmetic."""
from flint import acb, arb, ctx
import time
def U1(k, n, lam_mid, rad, prec, J, l=1):
    ctx.prec = prec
    nu = arb(l)/arb(k)
    lam = acb(arb(lam_mid, rad), arb(0, rad))       # box in complex lam
    a = nu*l*l + acb(0,1)*l*lam
    c0, c1, s = acb(0), acb(1), acb(1)
    for j in range(1, J):
        cj = (a*c1 - acb(0,1)*l*c0)/(nu*((n+2*j)**2-n*n))
        c0, c1 = c1, cj; s += cj
    return s
for k, prec, J in [(1e3,128,450),(1e4,256,700),(1e5,512,1200),(1e6,2048,2200)]:
    for rad in [0, 1e-6, 1e-12, 1e-30]:
        t=time.time(); s=U1(int(k),1,0.5,rad,prec,J); dt=time.time()-t
        print(f"k={k:g} prec={prec} box radius in lam={rad:g}: |U(1)| mid={float(abs(s.mid())):.3e} enclosure radius={float(s.rad()):.2e} time={dt*1e3:.1f} ms")
