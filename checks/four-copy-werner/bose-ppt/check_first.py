"""Exact first-PPT duality and exchangeable-extension arithmetic, stdlib only."""
from fractions import Fraction as F
from itertools import combinations,product
from math import prod,comb
n=4
cols=list(product([0,1],range(n+1)))
rows=list(product([1,-1],range(n+1)))
def term(d,s,p):
    return F(s,d) if p else (1-F(s,d))/(d*d-1)
def qpart(j,m):
    signs=[-1]*j+[1]*(n-j)
    return sum(prod(term(3,s,t in M) for t,s in enumerate(signs))
               for M in combinations(range(n),m))/comb(n,m)
T=[[6*24**4*term(2,s,a)*qpart(j,m) for a,m in cols] for s,j in rows]
W=[2*(-1)**m*2**(4-m) if a else 0 for a,m in cols]
x=list(map(F,[24,0,12,0,0,0,12,2,1,0]));x=[q/51 for q in x]
y=[0,0,F(1,544),F(13,1088),F(15,2176),0,0,0,F(1,3264),0]
optimum=F(-60,17)
slacks=[sum(q*p for q,p in zip(r,x)) for r in T]
dual=[w-optimum-sum(p*r[j] for p,r in zip(y,T)) for j,w in enumerate(W)]
assert sum(x)==1 and min(x)>=0 and min(slacks)>=0
assert min(y)>=0 and min(dual)>=0
assert sum(p*w for p,w in zip(x,W))==optimum
print('first PPT exact optimum',optimum,'dual column slacks',dual)
# T-filtered activation seed numerator uses the unnormalized seed P₂P₃+6Q₂Q₃.
for a,b in product([-1,1],repeat=2):
    assert term(2,a,1)*term(3,b,1)+6*term(2,a,0)*term(3,b,0)>=0
t=F(5)
trace=F(3)+2*t*t+2/t**2
passive=F(5,3)*(F(3,2)+F(2,t*t))
for k in range(1,8):
    assert -16+(k-1)*passive<0
print('seven-exchangeable all-cut PPT normalized marginal energy',
      (-16+6*passive)/(7*trace),'seed trace',trace)
