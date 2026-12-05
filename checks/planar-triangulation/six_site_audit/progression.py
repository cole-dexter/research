"""Exact AP local cost proof via admissible integer-gap tuples, independent of C++."""
from itertools import product, accumulate, combinations
from collections import defaultdict
T=(0,1,2,3,7)
R=(1,2,3)
def shifts(mask, delta):
    a=0
    for d in delta:
        a |= mask<<d
    return a
def mins():
    data=defaultdict(lambda:(14,set()))
    one=[100]*5
    for p in range(1,8):
        for gaps in product(range(1,8),repeat=p-1):
            items=(0,*accumulate(gaps))
            bit=sum(1<<v for v in items)
            tsize=shifts(bit,T).bit_count()
            if p<=4:
                one[p]=min(one[p],tsize-p)
            pair=shifts(bit,R)
            for q in range(max(0,p-4),min(p,10-p)+1):
                for selected in combinations(items,q):
                    v=sum(1<<x for x in selected)
                    cost=tsize+(shifts(v,T)|pair).bit_count()-p-q
                    earlier, hits=data[p+q]
                    if cost<earlier:
                        data[p+q]=(cost,{(bit,v)})
                    elif cost==earlier and cost<14:
                        hits.add((bit,v))
    assert one[1:]==[4,5,6,7]
    return dict(data)
def calc(gMax):
    k=[0,7,8,9,10,11,12,13,13]
    e=[0]
    patterns={}
    for g in range(1,gMax+1):
        options=[(e[-1],-1)] # actual transition -1 for spare unit
        for u in range(1,g):
            c=k[u] if u<len(k) else 14
            if g-c>=u:options.append((e[g-c]+u,u))
        best=max(z for z,u in options)
        e.append(best)
        patterns[g]=[u for z,u in options if z==best]
    for g,n in enumerate(e):
        bad=28*(n-2)>(g-7)**2
        expected=g>=12 and g%14 in (12,0,2)
        assert bad==expected, (g,n)
        if g>=14:
            offsets=(1,0,1,0,0,-1,-1,0,-1,-1,0,0,1,0)
            assert n==(g*g-14*g+105)//28+offsets[g%14]
        if bad:
            assert patterns[g] == ([g-14] if g>=26 else [(g-6)//2]),(g,n,patterns[g])
    return e
if __name__=='__main__':
    local=mins()
    print({u:(c,len(h)) for u,(c,h) in sorted(local.items())})
    assert [local[u][0] for u in range(1,11)]==[7,8,9,10,11,12,13,13,14,14]
    assert [local[u][1] for u in (3,4,5)]==[{(3,2)},{(3,3)},{(7,6)}]
    calc(200)
    print('unique extremal rows, exceptional costs & transition uniqueness through 200 verified')
