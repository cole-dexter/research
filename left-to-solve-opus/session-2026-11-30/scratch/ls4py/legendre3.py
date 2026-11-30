import itertools, sys
def paf(a,L):
    out=[]
    for s in range(1,L):
        c=[0,0,0]
        for i in range(L): c[(a[i]-a[(i+s)%L])%3]+=1
        out.append((c[0]-c[2], c[1]-c[2]))
    return tuple(out)
for L in [int(x) for x in sys.argv[1:]]:
    table={}
    for a in itertools.product(range(3),repeat=L):
        if a[0]!=0: continue  # global rotation by w normalizes a0=0 (PAF invariant under multiplying by unit)
        table.setdefault(paf(a,L),a)
    found=None
    for p,a in table.items():
        need=tuple((-2-x, -y) for x,y in p)
        if need in table: found=(a,table[need]); break
    print("L",L,"distinct PAF vectors",len(table),"pair",found); sys.stdout.flush()
