import itertools, sys
def partitions_min3(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0: yield []; return
    for p in range(min(n,maxp), 2, -1):
        for rest in partitions_min3(n-p, p): yield [p]+rest
def comp_of_cycles(parts):
    n = sum(parts); adjc = [set() for _ in range(n)]; s=0
    for p in parts:
        for i in range(p):
            u = s+i; v = s+(i+1)%p
            adjc[u].add(v); adjc[v].add(u)
        s+=p
    G = [ (set(range(n)) - adjc[u] - {u}) for u in range(n)]
    return G
def counts(G):
    n = len(G)
    nb = [sum(1<<v for v in G[u]) for u in range(n)]
    ind=conn=cdom=0
    full=(1<<n)-1
    for S in range(1<<n):
        # independent
        ok=True
        T=S
        while T:
            u=(T&-T).bit_length()-1; T&=T-1
            if nb[u]&S: ok=False;break
        if ok: ind+=1
        if S==0: continue
        # connected
        u=(S&-S).bit_length()-1
        reach=1<<u; frontier=reach
        while frontier:
            new=0; F=frontier
            while F:
                w=(F&-F).bit_length()-1; F&=F-1
                new |= nb[w]
            new &= S & ~reach
            reach|=new; frontier=new
        if reach==S:
            conn+=1
            dom = S
            T=S
            while T:
                w=(T&-T).bit_length()-1; T&=T-1
                dom|=nb[w]
            if dom==full: cdom+=1
    return ind,conn,cdom
for n in range(6, int(sys.argv[1])+1):
    d = n-3
    if not (d+1 <= n <= 2*d): continue
    rows=[]
    for parts in partitions_min3(n):
        G = comp_of_cycles(parts)
        c = counts(G)
        t = parts.count(3)
        form = t>=1 and n-3*t < 6
        rows.append((parts,c,form))
    for qi,name in enumerate(['i','N','Ndom']):
        mx = max(r[1][qi] for r in rows)
        maxs = [(r[0],r[2]) for r in rows if r[1][qi]==mx]
        flag = '' if all(f for _,f in maxs) else '  <-- COUNTEREXAMPLE'
        print(n,d,name,mx,maxs,flag)
