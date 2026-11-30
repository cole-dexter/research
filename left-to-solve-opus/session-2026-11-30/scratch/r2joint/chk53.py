from sympy import *
p=symbols('p',positive=True)
cu=p**5-p**4+p**2-p+1; du=p**4-p**2+p-1
Du=du+2*p*(p**2-p+1)
print('Du expand',expand(Du))
X=2*p-1
f=(Du-1)/3+(4*p**5+2*p**3-2*p-2)/(3*X)   # q^2 from relation (m=1)
# from k=1: q^3 = X*cu - 2 q^2 - 2  => need (X*cu-2f-2)^2 = f^3
g=together((X*cu-2*f-2)**2-f**3)
num,den=fraction(g)
num=expand(num); print('den',factor(den))
P=Poly(num,p); print(P.all_coeffs()[:4])
# check positivity for p>=5 numerically and via sturm-like check
vals=[(pp, num.subs(p,pp)) for pp in (5,7,11,13,17,100)]
print(vals)
print(real_roots(P))
