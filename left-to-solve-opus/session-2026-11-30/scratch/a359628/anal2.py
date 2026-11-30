import sys
def load(n):
    rows=[]
    for line in open(f'sw{n}.txt'):
        a,b,c=line.split(':')
        e=list(map(int,a.split())); N=int(b)
        blocks=[blk.split() for blk in c.strip().rstrip(';').split(';')]
        d=[[None if t=='-' else int(t) for t in blk] for blk in blocks]
        rows.append((e,N,d))
    return rows
def info(e):
    n=len(e); indeg=[0]*n
    for v in range(n): indeg[e[v]]+=1
    oncyc=[False]*n
    for v in range(n):
        x=v
        for _ in range(n): x=e[x]
        y=x
        while True:
            oncyc[y]=True; y=e[y]
            if y==x: break
    return indeg,oncyc
for n in range(5,10):
    rows=load(n)
    M=max(r[1] for r in rows)
    stats={}
    for e,N,d in rows:
        indeg,oncyc=info(e); mx=max(indeg)
        for z in range(n):
            if indeg[z]!=mx: continue
            for v in range(n):
                if v==z or e[v]==z: continue
                key=('leaf' if indeg[v]==0 else 'int')+('-cyc' if oncyc[v] else '-tree')+('/old_e_cyc' if oncyc[e[v]] else '/old_e_tree')+('/z_cyc' if oncyc[z] else '/z_tree')
                s=stats.setdefault(key,[0,0])
                s[0]+=1
                if d[v][z]<0: s[1]+=1
    print(n,{k:tuple(v) for k,v in sorted(stats.items())})
