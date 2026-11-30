import mpmath
mpmath.mp.dps=40
from sympy import primerange
P=[p for p in primerange(5,700000) if p%3==2]
lp=mpmath.mpf(0)
target=mpmath.log(mpmath.mpf(1)/3)
for i,p in enumerate(P):
    lp+=mpmath.log(mpmath.mpf(p*p)/(p*p+p+1))
    if lp<target:
        print("count",i+1,"prime",p,"margin",lp-target)
        prev=lp-mpmath.log(mpmath.mpf(p*p)/(p*p+p+1))
        print("prev margin",prev-target)
        break
