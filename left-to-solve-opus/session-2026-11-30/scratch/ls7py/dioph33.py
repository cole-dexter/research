import numpy as np, sys, itertools, math
from collections import defaultdict
A=int(sys.argv[1]); B=int(sys.argv[2])
bs=[]; as_=[]
for a in range(1,A+1):
    roots=[r for r in range(a) if (r*r-1)%a==0] if a>1 else [0]
    kmax=math.isqrt(a*B+1)
    for r in roots:
        k=np.arange(r if r>0 else a, kmax+1, a, dtype=np.int64) if a>1 else np.arange(2,kmax+1,dtype=np.int64)
        if a>1 and r==0: continue
        b=(k*k-1)//a
        b=b[(b>0)&(b<=B)]
        bs.append(b); as_.append(np.full(len(b),a,dtype=np.int32))
bs=np.concatenate(bs); as_=np.concatenate(as_)
print('edges',len(bs),flush=True)
order=np.lexsort((as_,bs)); bs=bs[order]; as_=as_[order]
# dedupe
keep=np.ones(len(bs),bool); keep[1:]=(bs[1:]!=bs[:-1])|(as_[1:]!=as_[:-1]); bs=bs[keep]; as_=as_[keep]
ub,start,cnt=np.unique(bs,return_index=True,return_counts=True)
sel=np.nonzero(cnt>=3)[0]
print('b with >=3 a-neighbors',len(sel),flush=True)
trip=defaultdict(list)
for i in sel:
    b=int(ub[i]); al=as_[start[i]:start[i]+cnt[i]].tolist()
    al=[a for a in al if a!=b]
    for t in itertools.combinations(al,3): trip[t].append(b)
found=0
for t,bl in trip.items():
    bl=[b for b in set(bl) if b not in t]
    if len(bl)>=3:
        found+=1
        if found<=10: print('FOUND',t,sorted(bl)[:6])
print('done, found',found)
