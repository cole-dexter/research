import sys, itertools
def diff_families(v):
    t=(v-1)//6
    # base blocks {0,a,b} with 0<a<b; differences set
    blocks=[]
    for a in range(1,v):
        for b in range(a+1,v):
            D={a%v,(-a)%v,b%v,(-b)%v,(b-a)%v,(a-b)%v}
            if len(D)==6: blocks.append((frozenset(D),(0,a,b)))
    # canonical: each orbit has 3 representatives with 0 (translates containing 0); use D as key
    seen={}
    for D,B in blocks:
        seen.setdefault(D,B)
    items=list(seen.items())
    # exact cover of Z_v^* by D's
    res=[]
    target=frozenset(range(1,v))
    bymin={}
    for D,B in items:
        bymin.setdefault(min(D),[]).append((D,B))
    def rec(covered,chosen):
        if len(covered)==v-1: res.append(list(chosen)); return
        x=min(target-covered)
        for D,B in items:
            if x in D and not (D&covered):
                chosen.append(B); rec(covered|D,chosen); chosen.pop()
    rec(frozenset(),[])
    return res
def strong_ok(v,fam):
    # choose translate of each base block, union = representatives of Z_v^*/{±1}, disjoint
    trans=[]
    for B in fam:
        opts=[]
        for s in range(v):
            R=frozenset((x+s)%v for x in B)
            if 0 in R: continue
            if any((-x)%v in R for x in R): continue
            opts.append(R)
        trans.append(opts)
    order=sorted(range(len(fam)),key=lambda i:len(trans[i]))
    def rec(k,used):
        if k==len(order): return True
        for R in trans[order[k]]:
            if R&used: continue
            neg=frozenset((-x)%v for x in R)
            if neg&used: continue
            if rec(k+1,used|R): return True
        return False
    return rec(0,frozenset())
for v in range(7,int(sys.argv[1])+1,6):
    fams=diff_families(v)
    bad=[f for f in fams if not strong_ok(v,f)]
    print(v,"families",len(fams),"strong-fail",len(bad), bad[:3],flush=True)
