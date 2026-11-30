from base import c_pe
from sympy import primerange
import itertools, sys
N=int(sys.argv[1]); r=int(sys.argv[2]); EX=[int(x) for x in sys.argv[3].split(',')]
P=[p for p in primerange(2,N) if p%3==2]
comp=[(p**e,c_pe(p,e)) for p in P for e in EX]
byp={p:[(p**e,c_pe(p,e)) for e in EX] for p in P}
cnt=0;hits=[]
for ps in itertools.combinations(P,r):
    for choice in itertools.product(*[byp[p] for p in ps]):
        Q=1;C=1
        for a,b in choice: Q*=a;C*=b
        d=Q-C
        if (2*(Q-1))%d==0: hits.append((ps,[x[0] for x in choice],2*(Q-1)//d))
        cnt+=1
print(cnt,hits[:20])
