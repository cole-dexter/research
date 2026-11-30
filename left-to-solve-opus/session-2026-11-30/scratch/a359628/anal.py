import sys
for n in range(5,10):
    rows=[]
    for line in open(f'sw{n}.txt'):
        a,b,c=line.split(':')
        e=list(map(int,a.split())); N=int(b)
        blocks=[blk.split() for blk in c.strip().rstrip(';').split(';')]
        d=[[None if t=='-' else int(t) for t in blk] for blk in blocks]
        rows.append((e,N,d))
    M=max(r[1] for r in rows)
    locmax=[r for r in rows if all((x is None or x<=0) for blk in r[2] for x in blk)]
    print(n,'classes',len(rows),'max',M,'local maxima (no strict improving switch):',[(r[0],r[1]) for r in locmax])
    # rule A: z = vertex of max e-indegree (any tie); redirect some v (e(v)!=z, v!=z) to z: does some such move not decrease? does every such move not decrease?
    failsAll=0; failsSome=0; nonopt=0
    for e,N,d in rows:
        if N==M: continue
        nonopt+=1
        indeg=[0]*n
        for v in range(n): indeg[e[v]]+=1
        mx=max(indeg); Z=[z for z in range(n) if indeg[z]==mx]
        moves=[d[v][z] for z in Z for v in range(n) if v!=z and e[v]!=z]
        if any(m<0 for m in moves): failsAll+=1
        if not any(m>0 for m in moves): failsSome+=1
    print('  nonopt',nonopt,' ruleA: some redirect-to-maxindeg decreases in',failsAll,'; no strictly improving redirect-to-maxindeg in',failsSome)
