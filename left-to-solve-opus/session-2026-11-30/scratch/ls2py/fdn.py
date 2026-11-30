import networkx as nx, itertools, numpy as np
from scipy.optimize import linprog
from fractions import Fraction
def fdn(G):
    nodes=list(G.nodes()); n=len(nodes); idx={v:i for i,v in enumerate(nodes)}
    N=[ (1<<idx[v]) | sum(1<<idx[u] for u in G[v]) for v in nodes]
    doms=[]
    for S in range(1,1<<n):
        if all(N[i]&S for i in range(n)):
            # minimal?
            minimal=True
            for i in range(n):
                if S>>i&1:
                    T=S&~(1<<i)
                    if all(N[j]&T for j in range(n)): minimal=False;break
            if minimal: doms.append(S)
    A=np.array([[1 if (S>>i)&1 else 0 for S in doms] for i in range(n)],dtype=float)
    res=linprog(-np.ones(len(doms)),A_ub=A,b_ub=np.ones(n),bounds=(0,None),method='highs')
    return -res.fun
hits=[]
for G in nx.graph_atlas_g():
    if G.number_of_nodes()==0: continue
    if min(d for _,d in G.degree())<2: continue
    v=fdn(G)
    if v>2+1e-9 and v<7/3-1e-9:
        hits.append((G.number_of_nodes(),list(G.edges()),v)); print("HIT",G.number_of_nodes(),list(G.edges()),v)
print("done",len(hits))
