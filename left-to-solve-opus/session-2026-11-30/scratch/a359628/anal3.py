from math import perm
def A(m): return sum(perm(m,k)*m**(m-k)//m for k in range(1,m+1)) - m**(m-1)
def load(n):
    rows=[]
    for line in open(f'mv{n}.txt'):
        a,c=line.split(':')
        e=list(map(int,a.split()))
        blocks=[blk.split() for blk in c.strip().rstrip(';').split(';')]
        d=[[None if t=='-' else int(t) for t in blk] for blk in blocks]
        rows.append((e,d))
    return rows
for n in range(4,10):
    rows=load(n); B=A(n-1)
    fail_weak=0; fail_strong=0; fail_maxin=0; fail_maxin_strong=0
    for e,d in rows:
        indeg=[0]*n
        for v in range(n): indeg[e[v]]+=1
        mx=max(indeg)
        good_weak=[v for v in range(n) if all(d[v][x]<=B for x in range(n) if x!=v and x!=e[v])]
        good_strong=[v for v in range(n) if all(d[v][x]<=B for x in range(n) if x!=v)]
        if not good_weak: fail_weak+=1
        if not good_strong: fail_strong+=1
        if not any(indeg[v]==mx for v in good_weak): fail_maxin+=1
        if not all(v in good_strong for v in range(n) if indeg[v]==mx): fail_maxin_strong+=1
    print(n,len(rows),'fail exists-v weak',fail_weak,'strong',fail_strong,'| no maxindeg v weak',fail_maxin,'| some maxindeg v not strong',fail_maxin_strong)
print()
for n in range(5,10):
    rows=load(n); B=A(n-1)
    for e,d in rows:
        good_weak=[v for v in range(n) if all(d[v][x]<=B for x in range(n) if x!=v and x!=e[v])]
        if not good_weak:
            N=sum(d[0][x] for x in range(n) if x!=0 and x!=e[0])
            print(n,e,'N=',N,'bound',(n-2)*B, 'max M per v',[max(d[v][x] for x in range(n) if x!=v and x!=e[v]) for v in range(n)],'A(n-1)=',B)
