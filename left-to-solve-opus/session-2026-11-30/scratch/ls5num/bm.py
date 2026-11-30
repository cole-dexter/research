import networkx as nx, numpy as np
from scipy.optimize import linprog
from networkx.generators.atlas import graph_atlas_g
def W(G, D, mu, nu, nodes):
    n=len(nodes)
    c=np.array([D[a][b] for a in nodes for b in nodes],float)
    Aeq=[];beq=[]
    for i in range(n):
        row=np.zeros(n*n); row[i*n:(i+1)*n]=1; Aeq.append(row); beq.append(mu[i])
    for j in range(n):
        row=np.zeros(n*n); row[j::n]=1; Aeq.append(row); beq.append(nu[j])
    r=linprog(c,A_eq=np.array(Aeq),b_eq=np.array(beq),bounds=(0,None),method='highs')
    return r.fun
def kappa(G,D,x,y,nodes,p=0.5):
    idx={v:i for i,v in enumerate(nodes)}
    def m(v):
        a=np.zeros(len(nodes)); a[idx[v]]=p
        for w in G[v]: a[idx[w]]+=(1-p)/G.degree(v)
        return a
    return (1-W(G,D,m(x),m(y),nodes))/(1-p)
bad=[]
cnt=0
for G in graph_atlas_g():
    n=G.number_of_nodes()
    if n<2 or not nx.is_connected(G): continue
    if nx.diameter(G)!=2: continue
    cnt+=1
    nodes=list(G.nodes()); D=dict(nx.all_pairs_shortest_path_length(G))
    ks=[kappa(G,D,x,y,nodes) for x,y in G.edges()]
    sharp = min(ks)>=1-1e-9 and any(abs(k-1)<1e-9 for k in ks)
    comp=nx.complement(G)
    rhs = all(comp.degree(v)<=1 for v in comp)
    if sharp!=rhs:
        bad.append((n,list(G.edges()),sharp,rhs,min(ks)))
        print("MISMATCH n=",n,"edges",list(G.edges()),"sharp",sharp,"rhs",rhs,"minkappa",round(min(ks),4),flush=True)
print("checked",cnt,"mismatches",len(bad))
