import networkx as nx, random, sys
sys.path.insert(0,'/tmp/claude-0/wf/scratch/ls6py')
from mdim import dims
random.seed(int(sys.argv[1]))
cnt=0; v1=[]; v2=[]
import time
t0=time.time()
while time.time()-t0<float(sys.argv[2]):
    n=random.randint(8,11)
    c=random.randint(1,4)
    m=n-1+c
    # random connected graph: random tree + c extra edges
    T=nx.random_labeled_tree(n, seed=random.randint(0,10**9)) if hasattr(nx,'random_labeled_tree') else nx.random_tree(n, seed=random.randint(0,10**9))
    G=nx.Graph(T)
    nonedges=[(a,b) for a in range(n) for b in range(a+1,n) if not G.has_edge(a,b)]
    for e in random.sample(nonedges,c): G.add_edge(*e)
    dv,de=dims(G)
    cnt+=1
    if abs(dv-de)>c: v1.append((n,list(G.edges()),dv,de,c)); print("V1",v1[-1],flush=True)
    degs=[d for _,d in G.degree()]
    if min(degs)>=2 and not all(d==2 for d in degs):
        if dv>2*c-1 or de>2*c-1: v2.append((n,list(G.edges()),dv,de,c)); print("V2",v2[-1],flush=True)
print("tested",cnt,len(v1),len(v2))
