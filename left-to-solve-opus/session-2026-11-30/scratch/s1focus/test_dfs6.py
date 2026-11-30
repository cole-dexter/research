from dfs6 import *
import random
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 11)
ADMs=[p for p in primerange(3,150) if p%3==2]
def allowed(p): return [4,7,10,13] if p==2 else [2,3,5,6,8]
tests=0; ok=0;done=0
while tests<60:
    W=random.choice([2,3,4,5,6])
    even=random.random()<0.7
    ps=sorted(random.sample(ADMs[:12],W-1 if even else W))+([2] if even else [])
    ps=sorted(ps)
    fac={p:random.choice(allowed(p)) for p in ps}
    Q=prod(p**e for p,e in fac.items()); c=prod(cpe(p,e) for p,e in fac.items())
    N,M,K=Q,c-1,Q
    tests+=1
    S=Search(N,M,K,W,even,LIM=10**5,cross=False,maxnodes=2*10**5)
    try: S.run()
    except RuntimeError as e:
        continue
    done+=1
    found=sorted(fac.items()) in S.sols
    ok+=found
    if not found: print('MISS',W,even,fac,S.sols,S.flags[:3])
print('found',ok,'of completed',done,'tests',tests)
S=Search(3,1,2,11,True).run(); print('W=11',S.nodes,S.leaves,S.pins,S.sols,len(S.flags))
