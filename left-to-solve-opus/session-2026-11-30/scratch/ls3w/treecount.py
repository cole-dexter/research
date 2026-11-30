import itertools, sys
import networkx as nx
from networkx.generators.nonisomorphic_trees import nonisomorphic_trees
def ff(d, t):
    p = 1.0
    for j in range(t): p *= (d - j)
    return p
def count_emb(T_edges, tv, adj, n):
    # count injective maps Fin tv -> Fin n mapping tree edges to edges; tree given with BFS order parents
    # build order
    nbrs = {i: [] for i in range(tv)}
    for a,b in T_edges: nbrs[a].append(b); nbrs[b].append(a)
    order = [0]; par = {0: None}
    for x in order:
        for y in nbrs[x]:
            if y not in par: par[y] = x; order.append(y)
    cnt = 0
    def rec(k, mp, used):
        nonlocal cnt
        if k == tv: cnt += 1; return
        x = order[k]; px = mp[par[x]]
        for v in adj[px]:
            if not (used >> v) & 1:
                mp[x] = v; rec(k+1, mp, used | (1 << v))
        mp.pop(x, None)
    for v in range(n):
        rec(1, {0: v}, 1 << v)
    return cnt
nmax = int(sys.argv[1])
worst = {}
for n in range(2, nmax+1):
    for G in nx.graph_atlas_g() if False else []: pass
from networkx.generators.atlas import graph_atlas_g
atlas = graph_atlas_g()  # all graphs up to 7 nodes
trees_by_t = {}
for t in range(1, 7):
    trees_by_t[t] = [list(T.edges()) for T in nonisomorphic_trees(t+1)] if t+1 >= 2 else []
viol = 0
best_ratio = {}
for G in atlas:
    n = G.number_of_nodes(); E = G.number_of_edges()
    if n < 2 or E == 0: continue
    adj = [list(G.neighbors(v)) for v in range(n)]
    d = 2*E/n
    for t in range(1, n):
        if d < t-1: continue
        bound = n*ff(d, t)
        for Te in trees_by_t[t]:
            c = count_emb(Te, t+1, adj, n)
            key = (t, tuple(sorted(Te)))
            if bound > 0:
                r = c/bound
                if key not in best_ratio or r < best_ratio[key][0]:
                    best_ratio[key] = (r, n, E, sorted(G.edges()))
            if c < bound - 1e-9:
                viol += 1
                if viol < 10: print("VIOL t", t, "tree", Te, "n", n, "E", E, "d", d, "count", c, "bound", bound, sorted(G.edges()))
print("violations", viol)
for k,v in sorted(best_ratio.items()):
    print(k, "min ratio %.4f" % v[0], "n", v[1], "E", v[2])
