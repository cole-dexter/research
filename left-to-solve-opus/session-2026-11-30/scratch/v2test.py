from base import c_pe
from sympy import primerange
import random, itertools
def v(n,l):
    if n==0: return 999
    k=0
    while n%l==0: n//=l;k+=1
    return k
P=[p for p in primerange(3,2000) if p%3==2]
random.seed(1)
stats={}
for trial in range(200000):
    r=random.randint(1,4)
    ps=random.sample(P,r)
    es=[random.choice([2,3,5,6,8,9]) for _ in ps]
    Q=1;C=1
    for p,e in zip(ps,es):
        Q*=p**e; C*=c_pe(p,e)
    d=Q-C
    a=v(d,2); b=v(Q-1,2)
    key=(r, a-b-1==0)
    stats[key]=stats.get(key,0)+1
    if a==b+1 and v(d,3)+1<=v(Q-1,3) and trial<10**9:
        stats[('both',r)]=stats.get(('both',r),0)+1
print(sorted(stats.items(),key=str))
