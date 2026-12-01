"""Exact support-sector check for all qutrit four-copy patterns of three row words."""
from collections import Counter, defaultdict
from itertools import combinations, product

PATTERNS = [(0,0,0), (0,0,1), (0,1,0), (0,1,1), (0,1,2)]
def h(x,y): return sum(a!=b for a,b in zip(x,y))
def sig(x,y): return (-1)**h(x,y)
def sec(x,y): return tuple((i,a,b) for i,(a,b) in enumerate(zip(x,y)) if a!=b)
def local(x,y,u,v):
    return (2*int(x==u and y==v)-int(x==y and u==v))

def verify(copies=4):
    columns=list(product(range(3),repeat=copies))
    tally=Counter()
    for pattern in product(PATTERNS,repeat=copies):
        rows=list(zip(*pattern))
        if len(set(rows))<3: continue
        tally['row patterns']+=1
        sectors=defaultdict(list)
        for i,x in enumerate(rows):
            for y in columns:
                sectors[sec(x,y)].append((i,y))
        funded=set()
        for d,entries in sectors.items():
            tally['sectors']+=1
            for (i,y),(j,v) in combinations(entries,2):
                coeff=1
                for values in zip(rows[i],y,rows[j],v): coeff*=local(*values)
                assert coeff==2**len(d)*sig(rows[i],rows[j])
            if len(entries)<3 or sig(rows[0],rows[1])*sig(rows[1],rows[2])*sig(rows[2],rows[0])>0:
                continue
            tally['negative triangles']+=1
            assert len(set(y for i,y in entries))==3
            for i,y in entries:
                for j,v in entries:
                    if i==j: continue
                    key=sec(rows[i],v)
                    assert sectors[key]==[(i,v)]
                    assert len(key)>=len(d)+1
                    assert key not in funded
                    funded.add(key)
        tally['distinct crossed singletons']+=len(funded)
    return tally

if __name__=='__main__':
    print(dict(verify()))
