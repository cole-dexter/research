from sympy import *
r=symbols('r'); M,Q2,Lam=symbols('M Q2 Lam')
rm,rp,rc=Rational(19,20),Integer(1),Integer(2)
F=1-2*M/r+Q2/r**2-Lam*r**2/3
sol=solve([F.subs(r,x) for x in (rm,rp,rc)],[M,Q2,Lam],dict=True)[0]
print(sol)
f=F.subs(sol)
Delta=factor(simplify(f*r**2)); print('Delta=',Delta)
fp=diff(f,r)
for n,x in (('-',rm),('+',rp),('c',rc)):
    k=abs(fp.subs(r,x))/2; print('kappa',n,k,float(k), 'f\'=',fp.subs(r,x))
km=abs(fp.subs(r,rm))/2;kp=abs(fp.subs(r,rp))/2;kc=abs(fp.subs(r,rc))/2
print('kp/km',float(kp/km),'kc/km',float(kc/km),' 3/5 km < kp:',Rational(3,5)*km<kp, 'kp-3/5km',float(kp-Rational(3,5)*km))
Ms,Qs=sol[M],sol[Q2]
rP=(3*Ms+sqrt(9*Ms**2-8*Qs))/2; print('rP',N(rP,20), 'other', N((3*Ms-sqrt(9*Ms**2-8*Qs))/2,10))
V0=f/r**2
print('V0\' check', simplify(diff(V0,r)+2*(r**2-3*Ms*r+2*Qs)/r**5))
Om2=V0.subs(r,rP); print('Omega',N(sqrt(Om2),20))
# Lyapunov: lambda = sqrt(-V0''(rP) * f^2 ... ) : lambda^2 = -(1/2) d^2V0/dx^2 / V0 (x tortoise)
d2=diff(V0,r,2).subs(r,rP)*f.subs(r,rP)**2
lam=sqrt(-d2/(2*Om2)); print('lambda_L',N(lam,20),'lam/2/km',N(lam/2/km,20))
g0=sqrt(f.subs(r,rP))/(2*rP)*sqrt(2-3*Ms/rP); print('gamma0 formula/km',N(g0/km,20))
print('Omega/km',N(sqrt(Om2)/km,12))
