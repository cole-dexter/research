"""non-rigorous floating-point cross-check of the bent-family criterion (independent formulas, scipy)."""
import numpy as np, math
from scipy.integrate import solve_ivp
c0=400/4301; a=0.95; r0=-3.95; M=6903/8602; Q2=3002/4301
km=20580/1552661; a0=0.6*km
f=lambda r: -c0*(r-a)*(r-1)*(r-2)*(r-r0)/r**2
fp=lambda r,e=1e-6: (f(r+e)-f(r-e))/(2*e)
rP=(3*M+math.sqrt(9*M*M-8*Q2))/2; Om2=f(rP)/rP**2; Om=math.sqrt(Om2)
lam=math.sqrt(f(rP)*(2-3*M/rP))/rP
h0=110**-0.5
def run(dout,s0,w,kK,s1,ys):
    K=kK*Om*lam
    def th(s):
        s=abs(s)
        if s<=s0: return math.pi/4,0.0
        if s>=s0+w: return math.pi/4+dout,0.0
        z=(s-s0)/w; return math.pi/4+dout*(3*z*z-2*z**3), dout*6*z*(1-z)/w
    def G(s):
        if abs(s)>=s1: return 0.0,0.0
        u=s/s1; return -K*s*(1-u*u)**2, -K*(1-u*u)*(1-5*u*u)
    out={}
    for sgn in (1,-1):
        rhs=lambda s,y: (lambda d:[d.real,d.imag])(sgn*np.exp(1j*th(s)[0])*f(y[0]+1j*y[1]))
        S=160 if sgn<0 else 60
        sol=solve_ivp(rhs,[0,S],[rP,0],rtol=1e-11,atol=1e-14,dense_output=True)
        for y in ys:
            E=y*y*Om2; worst=1e9; viol=0
            for s in np.linspace(0,S,40001)[1:]:
                r=complex(*sol.sol(s)); t,tp=th(s); g,gp=G(sgn*s)
                V0=f(r)/r**2; V1=f(r)*fp(r)/r
                best=-1e9
                for gam in (0,a0):
                    A=math.cos(2*t)*(V0.real-E)-math.sin(2*t)*V0.imag-g*g
                    B1=-2*math.sqrt(E)*gam*math.sin(2*t)-gp
                    C=math.cos(2*t)*(V1.real+gam*gam)-math.sin(2*t)*V1.imag-tp*tp/4
                    ci=A+h0*min(B1,0)+h0*h0*min(C,0)
                    cii=B1+h0*min(C,0) if A>=0 else -1
                    ok=(ci>0) or (cii>0)
                    if not ok: viol+=1
                    best=max(best,-1e9) 
                    worst=min(worst, ci if ci>0 else (cii*1e-3 if cii>0 else min(ci,cii)))
            out[(sgn,y)]=(viol,worst)
    return out
print('P15_03', run(0.3,15,15,0.85,14.9,[0.436,0.7,1.026]))
print('P25_03', run(0.3,25,15,0.85,14.9,[0.406,0.436]))
print('P25_04', run(0.4,25,15,0.85,14.9,[0.356,0.406]))
print('P15_03 outside range (should violate at 0.30):', run(0.3,15,15,0.85,14.9,[0.30]))
