import itertools, sys
d = int(sys.argv[1])
words = list(itertools.product((0,1,2), repeat=d))  # 2 = joker
n = len(words)
def dist(u,v):
    return sum(1 for a,b in zip(u,v) if (a,b) in ((0,1),(1,0)))
adj = [0]*n
for i in range(n):
    m = 0
    for j in range(n):
        if i!=j:
            dd = dist(words[i],words[j])
            if 1 <= dd <= 2: m |= 1<<j
    adj[i] = m
best = [0, None]
sys.setrecursionlimit(10000)
def color_bound(P):
    # greedy coloring order; returns list of (vertex, color) sorted
    order = []; color = 0
    U = P
    while U:
        color += 1
        Q = U
        while Q:
            v = (Q & -Q).bit_length()-1
            Q &= ~(1<<v); Q &= ~adj[v]
            U &= ~(1<<v)
            order.append((v,color))
    return order
def expand(R, P, size):
    order = color_bound(P)
    for v, c in reversed(order):
        if size + c <= best[0]: return
        R2 = R | (1<<v)
        P2 = P & adj[v]
        if P2:
            expand(R2, P2, size+1)
        elif size+1 > best[0]:
            best[0] = size+1; best[1] = R2
            print("new best", best[0], flush=True)
        P &= ~(1<<v)
# symmetry: WLOG include the all-joker word? Not valid in general; just fix first vertex choices by full search
expand(0, (1<<n)-1, 0)
print("d", d, "max", best[0])
S = [words[i] for i in range(n) if best[1]>>i & 1]
print(S)
