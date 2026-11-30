import itertools, sys
def graphs(n):
    pairs=list(itertools.combinations(range(n),2))
    seen=set()
    perms=list(itertools.permutations(range(n)))
    for mask in range(1<<len(pairs)):
        E=[pairs[i] for i in range(len(pairs)) if mask>>i&1]
        # connected
        adj=[set() for _ in range(n)]
        for a,b in E: adj[a].add(b); adj[b].add(a)
        st=[0]; s={0}
        while st:
            x=st.pop()
            for y in adj[x]:
                if y not in s: s.add(y); st.append(y)
        if len(s)<n: continue
        key=min(tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in E)) for p in perms) if n<=6 else None
        if key in seen: continue
        seen.add(key); yield E
def solvable(n,E):
    m=len(E)
    adj=[[] for _ in range(n)]
    for idx,(a,b) in enumerate(E): adj[a].append((b,idx)); adj[b].append((a,idx))
    # brute force with itertools over vertex colors then edge colors via backtracking
    for fv in itertools.product((1,2,3),repeat=n):
        # edges: search
        fe=[0]*m
        def rec(i):
            if i==m:
                phi=[fv[x]+sum(fe[e]+fv[y] for y,e in adj[x]) for x in range(n)]
                return all(phi[a]!=phi[b] for a,b in E)
            for c in (1,2,3):
                fe[i]=c
                if rec(i+1): return True
            return False
        if rec(0): return True
    return False
for n in range(3,int(sys.argv[1])+1):
    cnt=0; bad=0
    for E in graphs(n):
        cnt+=1
        if not solvable(n,E): bad+=1; print("COUNTEREX",n,E)
    print(n,cnt,bad); sys.stdout.flush()
