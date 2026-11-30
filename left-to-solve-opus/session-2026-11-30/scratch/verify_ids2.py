from fractions import Fraction as F
from base import cpe
from sympy import primerange
P=[p for p in primerange(2,200) if p%3==2]
def alpha(p,e): return sum(p**k for k in range(e) if k%3==(e-1)%3)
def beta(p,e):  return sum(p**k for k in range(e) if k%3!=(e-1)%3)
def eps(p,e):   return {1:p*p+p,2:p*p+1,0:p+1}[e%3]
for p in P:
    for e in range(1,13):
        q=p**e; c=cpe(p,e); r=F(c,q)
        checks={'closed':(p*p+p+1)*c == p**(e+2)+eps(p,e),
                'ab': c==1+(p-1)*alpha(p,e) and q-c==(p-1)*beta(p,e),
                'bounds': (F(p*p,p*p+p+1)<r<=1-F(1,p)+F(1,p*p) and r>1-F(1,p)) if e>=2 else True,
                'modp': (c%p==0)==(e%3==1),
                'odd': (c%2==1) if p>2 else True}
        bad=[k for k,v in checks.items() if not v]
        if bad: print(p,e,bad)
print("done")
