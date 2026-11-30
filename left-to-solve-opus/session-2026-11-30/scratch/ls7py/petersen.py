import networkx as nx, itertools
G = nx.petersen_graph()
E = list(G.edges()); m=len(E); n=G.number_of_nodes()
inc = {v:[i for i,e in enumerate(E) if v in e] for v in G}
odd=[]
for mask in range(1<<m):
    ok=True; d3=0
    for v in G:
        dg=sum((mask>>i)&1 for i in inc[v])
        if dg%2==0: ok=False;break
        if dg==3: d3|=1<<v
    if ok: odd.append((mask,d3))
print('odd subgraphs',len(odd))
best=99; bestt=None
full=(1<<m)-1
L=len(odd)
for a in range(L):
  for b in range(a,L):
    for c in range(b,L):
      ma,mb,mc=odd[a][0],odd[b][0],odd[c][0]
      for dd in range(c,L):
        md=odd[dd][0]
        if (ma|mb|mc|md)!=full: continue
        # multiplicity <=2: no edge in 3 or more
        three = (ma&mb&mc)|(ma&mb&md)|(ma&mc&md)|(mb&mc&md)
        if three: continue
        cnt=bin(odd[a][1]|odd[b][1]|odd[c][1]|odd[dd][1]).count('1')
        if cnt<best: best=cnt; bestt=(a,b,c,dd)
print('min #deg3 vertices',best)
