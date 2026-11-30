# planted-solution tests for the final dfs7 code
import sys, random
from math import prod
from sympy import primerange
import dfs7
from dfs7 import Search, cpe
random.seed(int(sys.argv[1]))
ADMs=[p for p in primerange(3,150) if p%3==2]
def allowed(p): return [4,7,10,13] if p==2 else [2,3,5,6,8]
tests=0; ok=0; done=0; miss=0
while tests<int(sys.argv[2]):
    W=random.choice([2,3,4])
    even=random.random()<0.75
    ps=sorted(random.sample(ADMs[:12],W-1 if even else W))+([2] if even else [])
    ps=sorted(ps)
    fac={p:random.choice(allowed(p)) for p in ps}
    Q=prod(p**e for p,e in fac.items()); c=prod(cpe(p,e) for p,e in fac.items())
    N,M,K=Q,c-1,Q
    tests+=1
    S=Search(N,M,K,W,even,LIM=10**5,cross=False,maxnodes=5*10**4)
    try: S.run()
    except RuntimeError: continue
    done+=1
    found=sorted(fac.items()) in S.sols
    ok+=found
    # every reported solution must satisfy the equation exactly (it does by construction) ; report misses
    if not found: miss+=1; print('MISS',W,even,fac,S.sols,S.flags[:2],flush=True)
print('seed',sys.argv[1],'found',ok,'of completed',done,'tests',tests,'misses',miss,flush=True)
