from cub import c_pe, c_brute
from sympy import primerange
import itertools, sys
# sanity
for n in [4,8,16,25,125,121,100,200,5**4,11**3,4*25*121]:
    from sympy import factorint
    C=1
    for p,e in factorint(n).items(): C*=c_pe(p,e)
    assert C==c_brute(n),n
N=int(sys.argv[1]); r=int(sys.argv[2]); EX=[int(x) for x in sys.argv[3].split(',')]
P=[p for p in primerange(2,N) if p%3==2]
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
