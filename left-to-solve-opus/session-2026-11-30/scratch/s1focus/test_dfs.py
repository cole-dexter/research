# correctness tests of dfs2 on planted solutions
from dfs2 import *
import random
random.seed(1)
# test 1: s=3, Q=16: 5c=3Q+2
S=Search(5,3,2,1,True,LIM=10**4).run(); print('s=3 W=1 even',S.sols,S.nodes)
# s=2p: Q=p^2 : (2p+2)c = 2p Q + 2  (odd, W=1)
for p in [5,11,17]:
    S=Search(2*p+2,2*p,2,1,False,LIM=10**4).run(); print('s=2p',p,S.sols,S.nodes)
# planted: random Q0 with omega W, set N=3,M=1,K=3c-Q (if K>0)
ADMs=[p for p in primerange(3,200) if p%3==2]
def allowed(p): return [4,7,10] if p==2 else [2,3,5,6]
tests=0
while tests<12:
    W=random.choice([3,4,5,6])
    ps=sorted(random.sample(ADMs[:12],W-1))+[2]
    ps=sorted(ps)
    fac={p:random.choice(allowed(p)) for p in ps}
    Q=prod(p**e for p,e in fac.items()); c=prod(cpe(p,e) for p,e in fac.items())
    K=3*c-Q
    if K<=0: continue
    tests+=1
    S=Search(3,1,K,W,True,LIM=10**5,cross=False,maxnodes=2*10**6)
    try:
        S.run()
    except RuntimeError as e:
        print('nodelimit',fac); continue
    found=sorted(fac.items()) in [sorted(x) for x in S.sols]
    print(W,fac,'K=',K,'found',found,'nsols',len(S.sols),'nodes',S.nodes,'flags',len(S.flags))
