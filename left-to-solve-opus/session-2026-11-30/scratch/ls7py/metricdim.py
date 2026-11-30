import itertools, sys
def pred(m,n,e,f):
    dx = abs(e[0]-f[0]); dy = abs(e[1]-f[1])
    gain = dx+dy-1; gainp = abs(dy-dx)-1
    def corner(v): return (v[0]==0 or v[0]+1==n) and (v[1]==0 or v[1]+1==m)
    ce, cf = corner(e), corner(f)
    if (not ce) and (not cf) and 0 < gainp and gainp%2==0 and gainp//2 + 2 <= min(dx,dy): return 4
    if gain == 1 or (gain%2==1 and (((gainp <= 1 or (3 <= gainp and gain - gainp <= 2)) and (ce or cf)) or (ce and cf))): return 2
    return 3
def dist_matrix(m,n,e,f):
    V = [(x,y) for x in range(n) for y in range(m)]
    def g(u,v): return abs(u[0]-v[0])+abs(u[1]-v[1])
    D = [[min(g(u,v), g(u,e)+1+g(f,v), g(u,f)+1+g(e,v)) for v in V] for u in V]
    return V, D
def resolves(D, S, N):
    seen=set()
    for u in range(N):
        t = tuple(D[u][s] for s in S)
        if t in seen: return False
        seen.add(t)
    return True
def mdim(V,D,kmax):
    N=len(V)
    for k in range(1,kmax+1):
        for S in itertools.combinations(range(N),k):
            if resolves(D,S,N): return k
    return None
M = int(sys.argv[1])
mism = []
total=0
for m in range(2,M+1):
  for n in range(2,M+1):
    V = [(x,y) for x in range(n) for y in range(m)]
    for i,e in enumerate(V):
      for f in V[i+1:]:
        if abs(e[0]-f[0])+abs(e[1]-f[1]) < 2: continue
        total+=1
        p = pred(m,n,e,f)
        _,D = dist_matrix(m,n,e,f)
        d = mdim(V,D,p)  # returns first k<=p resolving
        if d != p:
            mism.append((m,n,e,f,p,d))
print('total',total,'mismatches',len(mism))
for x in mism[:40]: print(x)
