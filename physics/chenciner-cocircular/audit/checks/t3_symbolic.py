import sympy as sp
from fractions import Fraction as Fr
s,t,u,b,j=sp.symbols('s t u b j',positive=True)
pA=1-(1+s)*sp.exp(-s); pB=s-1+sp.exp(-s)
Lp=lambda e:sp.simplify(sp.integrate(sp.expand(e*sp.exp(-s*t)),(s,0,sp.oo)))
Ai,Bi=Lp(pA),Lp(pB)
print('A_inf',sp.simplify(Ai-1/(t*(t+1)**2))==0,' B_inf',sp.simplify(Bi-1/(t**2*(t+1)))==0)
f=(3*t-1)/(4*t**2*(t+1)**2); g=(3*t+4)/(4*t**2*(t+1)**2)
print('f,g (28)',sp.simplify(Ai-Bi/4-f)==0,sp.simplify(Bi-Ai/4-g)==0)
print("f' ",sp.simplify(sp.diff(f,t)+(9*t**2-t-2)/(4*t**3*(t+1)**3))==0)
print("f''",sp.simplify(sp.diff(f,t,2)-(18*t**3+2*t**2-7*t-3)/(2*t**4*(t+1)**4))==0)
print("f'''",sp.simplify(-sp.diff(f,t,3)-3*(30*t**4+10*t**3-15*t**2-15*t-4)/(2*t**5*(t+1)**5))==0)
for num,claim in ((9*t**2-t-2,6+17*u+9*u**2),(18*t**3+2*t**2-7*t-3,10+51*u+56*u**2+18*u**3),(30*t**4+10*t**3-15*t**2-15*t-4,6+105*u+195*u**2+130*u**3+30*u**4)):
    print(' shift t=1+u:',sp.expand(num.subs(t,1+u)-claim)==0)
# (20)
print('(20)',sp.simplify(sp.diff(pA,s)*pB-pA*sp.diff(pB,s)-sp.exp(-s)*(s**2-4*sp.sinh(s/2)**2).rewrite(sp.exp))==0)
print('pB-pA',sp.simplify(pB-pA-(s-2+(s+2)*sp.exp(-s)))==0, sp.simplify(sp.diff(pB-pA,s)-pA)==0)
# (22)
num=Lp(s*pA); den=Lp(s*pB); c=t*(3*t+1)/((t+1)*(3*t+2))
print('(22) ratio',sp.simplify(num/den-c)==0,' num',sp.simplify(num-(t**-2-(t+1)**-2-2*(t+1)**-3))==0,' den',sp.simplify(den-(2*t**-3-t**-2+(t+1)**-2))==0)
print("c'",sp.simplify(sp.diff(c,t)-2*(6*t**2+6*t+1)/((t+1)**2*(3*t+2)**2))==0)
cb=c.subs(t,b); print('P(b)',sp.expand(sp.simplify(((2*b-1)-cb*(2-b))*(b+1)*(3*b+2)))) ; print('P(7/10)',sp.Rational(7,10)**3*9+2*sp.Rational(49,100)-sp.Rational(21,10)-2)
# (34)
h=b*g.subs(t,j*b); print('(34)',sp.simplify(sp.diff(h,b,2)-(9*b**3*j**3+24*b**2*j**2+16*b*j+4)/(2*b**3*j**2*(b*j+1)**4))==0)
# densities of C,U,U(.+1): A=C-U(t+1), B=U-C
print('A dens',sp.simplify((1-sp.exp(-s))-s*sp.exp(-s)-pA)==0,' B dens',sp.simplify(s-(1-sp.exp(-s))-pB)==0)
# exact rational (38),(39)
fF=lambda x:(3*x-1)/(4*x*x*(x+1)**2); gF=lambda x:(3*x+4)/(4*x*x*(x+1)**2)
be=Fr(7,10); E=sum(fF(Fr(k))+be*gF(k*be) for k in range(1,9))+(1+1/be**2)/128-Fr(9,4)+Fr(3,2)*be
print('E =',E, float(E)); print(' matches paper:',E==Fr(-1794985965991645696553,84600393758389463834880))
print('E+(1-beta)/18 =',E+(1-be)/18,float(E+(1-be)/18),' matches:',E+(1-be)/18==Fr(-76995880670364259861,16920078751677892766976))
# true F(0.7), F'(1)
import mpmath as mp
F=lambda bb: mp.nsum(lambda k: fF(k)+bb*gF(k*bb),[1,mp.inf])-mp.mpf(9)/4+1.5*bb
print('F(0.7)=',F(mp.mpf('0.7')),' F(1)=',F(mp.mpf(1)),' F\'(1)~',(F(mp.mpf(1))-F(mp.mpf('0.9999')))/1e-4, ' 1/18=',1/18)
print('sum j^-3, j>8:',mp.zeta(3)-sum(mp.mpf(k)**-3 for k in range(1,9)),'<= 1/128 =',1/128)
