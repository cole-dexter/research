from dfs2 import *
import random
random.seed(7)
ADMs=[p for p in primerange(3,120) if p%3==2]
def allowed(p): return [4,7,10] if p==2 else [2,3,5,6]
tests=0; ok=0
while tests<25:
    W=random.choice([2,3,4,5])
    even=random.random()<0.6
    ps=sorted(random.sample(ADMs[:10],W-1 if even else W))+([2] if even else [])
    ps=sorted(ps)
    fac={p:random.choice(allowed(p)) for p in ps}
    Q=prod(p**e for p,e in fac.items()); c=prod(cpe(p,e) for p,e in fac.items())
    N,M,K=Q,c-1,Q
    tests+=1
    S=Search(N,M,K,W,even,LIM=10**5,cross=False,maxnodes=3*10**5)
    try: S.run()
    except RuntimeError as e:
        print('nodelimit',fac); continue
    found=sorted(fac.items()) in [sorted(x) for x in S.sols]
    ok+=found
    print(W,even,fac,'found',found,'nsols',len(S.sols),'nodes',S.nodes,'flags',len(S.flags))
print('ok',ok,'of',tests)
