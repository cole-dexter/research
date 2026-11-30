from mpmath import mp, mpf, log, exp
from sympy import primerange
mp.dps=40
ps=[p for p in primerange(5,10**6) if p%3==2]
s=mpf(0); k=0; target=log(mpf(1)/3)
for p in ps:
    s+=log(mpf(p*p)/(p*p+p+1)); k+=1
    if s<target: print("odd only: k=",k,"p=",p,"prod=",exp(s)); break
    last=(k,p,exp(s))
print("previous:",last, "margin above 1/3:", last[2]-mpf(1)/3)
