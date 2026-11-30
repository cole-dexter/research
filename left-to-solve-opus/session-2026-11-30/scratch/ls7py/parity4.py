import networkx as nx, itertools
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4
def min_deg3(G, maxK=None):
    E=list(G.edges(keys=True)) if G.is_multigraph() else list(G.edges())
    V=list(G.nodes())
    inc={v:[i for i,e in enumerate(E) if v in e[:2]] for v in V}
    for v in V: assert len(inc[v])==3, (v,inc[v])
    pool=IDPool()
    x=lambda e,i: pool.id(('x',e,i))
    y=lambda v: pool.id(('y',v))
    cl=[]
    for i in range(4):
        for v in V:
            a,b,c=[x(e,i) for e in inc[v]]
            # odd parity: a xor b xor c = 1
            for sa,sb,sc in itertools.product([1,-1],repeat=3):
                # forbid assignments with even number of trues
                trues=sum(1 for s in (sa,sb,sc) if s==1)
                if trues%2==0: cl.append([-sa*a,-sb*b,-sc*c])
            # deg3 -> y_v
            cl.append([-a,-b,-c,y(v)])
    for e in range(len(E)):
        cl.append([x(e,i) for i in range(4)])
        for t in itertools.combinations(range(4),3): cl.append([-x(e,i) for i in t])
    best=None
    for K in range(0, len(V)+1):
        card=CardEnc.atmost([y(v) for v in V], bound=K, vpool=pool, encoding=EncType.seqcounter)
        s=Glucose4(bootstrap_with=cl+card.clauses)
        r=s.solve(); s.delete()
        if r: return K
    return None
def flower(n):
    G=nx.Graph()
    for i in range(n):
        G.add_edges_from([(('a',i),('b',i)),(('a',i),('c',i)),(('a',i),('d',i)),(('b',i),('b',(i+1)%n))])
    cyc=[('c',i) for i in range(n)]+[('d',i) for i in range(n)]
    for j in range(2*n): G.add_edge(cyc[j],cyc[(j+1)%(2*n)])
    return G
tests={}
tests['petersen']=nx.petersen_graph()
# Tietze: replace vertex 0 of Petersen by triangle
P=nx.petersen_graph(); T=nx.Graph(P); nb=list(P.neighbors(0)); T.remove_node(0)
T.add_edges_from([('t0','t1'),('t1','t2'),('t2','t0')]); 
for k,u in enumerate(nb): T.add_edge(('t%d'%k),u)
tests['tietze']=T
for n in (5,7): tests['J%d'%n]=flower(n)
# dot product of two Petersens (Blanusa-type 18 vertex snarks)
def dot(G1,G2):
    # remove adjacent x,y from G1 (edge xy) -> 4 vertices of degree 2: a,b (nbrs of x), c,d (nbrs of y)
    # remove edge uv and uw? standard: remove two independent edges from G2: e=(p,q), f=(r,s)
    x,y=list(G1.edges())[0]
    a,b=[t for t in G1.neighbors(x) if t!=y]; c,d=[t for t in G1.neighbors(y) if t!=x]
    H1=nx.relabel_nodes(G1,lambda t:('1',t)); H1.remove_nodes_from([('1',x),('1',y)])
    H2=nx.relabel_nodes(G2,lambda t:('2',t))
    E2=list(G2.edges())
    for (p,q),(r,s) in itertools.combinations(E2,2):
        if len({p,q,r,s})==4: break
    H2.remove_edges_from([(('2',p),('2',q)),(('2',r),('2',s))])
    G=nx.union(H1,H2)
    G.add_edges_from([(('1',a),('2',p)),(('1',b),('2',q)),(('1',c),('2',r)),(('1',d),('2',s))])
    return G
B=dot(nx.petersen_graph(),nx.petersen_graph())
tests['dot18']=B
for name,G in tests.items():
    assert all(d==3 for _,d in G.degree()), name
    print(name, G.number_of_nodes(), 'bridgeless', not nx.has_bridges(G), 'min deg3 vertices', min_deg3(G), flush=True)
