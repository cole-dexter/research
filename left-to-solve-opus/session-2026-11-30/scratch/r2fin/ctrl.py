from lib import *
from math import gcd
import itertools
# brute force: integer bases x<y (=5 mod 6, coprime), exps a,b in {2..12}, check delta | 2(Q-1) with odd quotient
hits=[]
xs=[x for x in range(5,400) if x%6==5]
for x in xs:
    for y in range(x+6, 2*x*x, 6):
        if gcd(x,y)!=1: continue
        for a in [2,3,5,6,8,9,11,12]:
            for b in [2,3,5,6,8,9,11,12]:
                Q=x**a*y**b; d=Q-cpp(x,a)*cpp(y,b)
                if d>0 and (2*(Q-1))%d==0:
                    hits.append((x,a,y,b,2*(Q-1)//d))
print("brute integer-base hits:",hits[:30],len(hits))
