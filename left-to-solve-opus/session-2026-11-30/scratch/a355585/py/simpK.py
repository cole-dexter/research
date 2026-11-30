import sympy as sp
c,s,r=sp.symbols('c s r', real=True)
I=sp.I
L=c/(2-c**2+s*r)
W=L*(c+I*s)
N=c*s*(7-4*c**2)-c*r*(4*c**2-3)-I*(2-c**2+s*r)*(4*c**2-1)
K=(W+1)*N/(I*c-2*s-r)
# reduce modulo s^2=1-c^2, r^2=4-c^2 : rationalize
num,den=sp.fraction(sp.together(K))
# multiply by conjugate of denominator pieces
def red(e):
    e=sp.expand(e)
    for _ in range(6):
        e=sp.expand(e.subs({s**2:1-c**2, r**2:4-c**2}))
        e=sp.expand(e.replace(lambda t: t.is_Pow and t.base in (s,r) and t.exp>=2, lambda t: t.base**(t.exp-2)*((1-c**2) if t.base==s else (4-c**2))))
    return e
den_c=den.subs(I,-I)
num2=red(num*den_c); den2=red(den*den_c)
print("den2:",sp.factor(den2))
ReK=sp.simplify(red(sp.re(num2)) if False else None)
num2r=red(sp.expand((num2+num2.subs(I,-I))/2)); num2i=red(sp.expand((num2-num2.subs(I,-I))/(2*I)))
print("Re num:",sp.factor(num2r))
print("Im num:",sp.factor(num2i))
