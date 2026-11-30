import random, math
from sympy import primerange
import sys; sys.path.insert(0,'.')
from base2 import c_pp
random.seed(1)
def Xreal(parts):
    r=1.0
    for p,e in parts: r*=c_pp(p,e)/p**e
    return 2/(1-r)   # ignoring 1/Q
for X0 in (9,15,21):
  for n in (3,4,6,8,10):
    lo=int((X0+1)/2); hi=int(4*n*X0)
    pr=[p for p in primerange(lo,hi) if p%6==5]
    best=None
    for t in range(20000):
        S=random.sample(pr,n)
        parts=[(p,random.choice([2,3,5])) for p in S]
        x=Xreal(parts)
        if best is None or abs(x-X0)<abs(best[0]-X0): best=(x,sorted(parts))
    print(X0,n,round(best[0],5),best[1])
