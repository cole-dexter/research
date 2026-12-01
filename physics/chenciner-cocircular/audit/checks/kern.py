"""Kernels of hexagon:2610.00526, computed independently of the paper's integrals.
tanh(Ls/2) = 1 + 2 sum_{m>=1} (-1)^m e^{-mLs}  =>  phi_L(t) = 2*T[phi_inf](t) - phi_inf(t),
T[phi](t) = sum_{m>=0} (-1)^m phi(t+mL)  (alternating series, Cohen-Villegas-Zagier acceleration).
Also sum_{m>=0} phi_L(t+mL) = T[phi_inf](t)   (image tower of one body)."""
import numpy as np
from scipy.integrate import quad
N=34
def _cvz(n):
    d=(3+8**0.5)**n; d=(d+1/d)/2; b=-1.0; c=-d; w=[]
    for k in range(n):
        c=b-c; w.append(c/d); b=(k+n)*(k-n)*b/((k+0.5)*(k+1))
    return np.array(w)
W=_cvz(N); SG=np.array([(-1)**k for k in range(N)])
INF={
 'k':lambda t:1/t, 'U':lambda t:1/t**2, 'C':lambda t:1/(t*(t+1)),
 'U1':lambda t:1/(t+1)**2,
 'A':lambda t:1/(t*(t+1)**2), 'B':lambda t:1/(t**2*(t+1)),
 'f':lambda t:(3*t-1)/(4*t**2*(t+1)**2), 'g':lambda t:(3*t+4)/(4*t**2*(t+1)**2),
 'f1':lambda t:-(9*t*t-t-2)/(4*t**3*(t+1)**3),
 'f2':lambda t:(18*t**3+2*t*t-7*t-3)/(2*t**4*(t+1)**4),
}
def tower(name,t,L):
    t=np.asarray(t,float); m=np.arange(N)
    return (INF[name](t[...,None]+m*L)*(W)).sum(-1)   # W already carries the alternating structure
def ker(name,t,L):
    t=np.asarray(t,float)
    return 2*tower(name,t,L)-INF[name](t)
def pA(s):
    s=np.asarray(s,float); return np.where(s<1e-3, s*s/2-s**3/3+s**4/8, -np.expm1(-s)-s*np.exp(-s))
def pB(s):
    s=np.asarray(s,float); return np.where(s<1e-3, s*s/2-s**3/6+s**4/24, s+np.expm1(-s))
DENS={'A':pA,'B':pB,'f':lambda s:pA(s)-pB(s)/4,'g':lambda s:pB(s)-pA(s)/4}
def latsum(name,d,L):
    """d*sum_{j>=1} phi_L(j d) = int tanh(Ls/2) p(s) d/(e^{ds}-1) ds"""
    p=DENS[name]
    fn=lambda s: np.tanh(L*s/2)*float(p(s))*d/np.expm1(d*s) if s>0 else 0.0
    pts=sorted(set([min(x,59.) for x in (0.3/L,3/L,30/L,1.0,5.0,1/d,5/d)]))
    edges=[0]+pts+[60/min(d,1.0)+60]
    tot=0
    for a,b in zip(edges[:-1],edges[1:]):
        if b>a: tot+=quad(fn,a,b,epsabs=1e-15,epsrel=1e-13,limit=200)[0]
    return tot
