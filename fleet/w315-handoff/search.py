from model import *
import sys,time
def least(vals):
    for L in range(2,16):
        f=flags(vals,L)
        if f: return f,L
    return 0,0
def minrows(s):
    f,L=least(activeMask(s))
    out=[]
    while f:
        b=f&-f; f^=b
        i=findIndex(b); d=i//board+1; a=i%board-14*d
        out.append((a,d))
    return out,L
def cands(s,a,d):
    left=remaining(s,a,d); out=[]
    while left:
        b=left&-left; left^=b
        out.append((b.bit_length()-1)//stride)
    return out
CENTER=115
def pick(s,variant):
    rows,L=minrows(s)
    if not rows: return None
    if variant==0:   # first min row (lowest flag bit), candidate nearest center
        c=cands(s,*rows[0]); return min(c,key=lambda p:(abs(p-CENTER),p))
    if variant==1:   # over all min rows, most frequent then nearest center
        from collections import Counter
        cnt=Counter(p for r in rows for p in cands(s,*r))
        return min(cnt,key=lambda p:(-cnt[p],abs(p-CENTER),p))
    if variant==2:   # nearest center among all min rows
        ps={p for r in rows for p in cands(s,*r)}
        return min(ps,key=lambda p:(abs(p-CENTER),p))
    if variant==3:   # most frequent over rows with count <= L+1, restricted to candidates of min rows
        from collections import Counter
        vals=activeMask(s); f=flags(vals,L+1); cnt=Counter()
        while f:
            b=f&-f; f^=b
            i=findIndex(b); d=i//board+1; a=i%board-14*d
            for p in cands(s,a,d): cnt[p]+=1
        ps={p for r in rows for p in cands(s,*r)}
        return min(ps,key=lambda p:(-cnt[p],abs(p-CENTER),p))
    if variant==4:   # most frequent over min rows, tie: farthest from center
        from collections import Counter
        cnt=Counter(p for r in rows for p in cands(s,*r))
        return min(cnt,key=lambda p:(-cnt[p],-abs(p-CENTER),p))
class Cap(Exception): pass
def solve(s,variant,cap,stat):
    """returns tree: None for conflict leaf, or (p,left,right). s must be given unpropagated"""
    s,_=propagate(s)
    if s is None: return None
    p=pick(s,variant)
    if p is None: raise Exception('SAT? no rows left')
    stat[0]+=1
    if stat[0]>cap: raise Cap()
    l=solve(choose(s,p),variant,cap,stat)
    r=solve(erase(s,p),variant,cap,stat)
    return (p,l,r)
if __name__=='__main__':
    which=sys.argv[1]; variant=int(sys.argv[2]); cap=int(sys.argv[3])
    s0={'h2':choose(erase(initial,107),105),'h3':erase(erase(initial,107),105)}[which]
    stat=[0]; t=time.time()
    try:
        tr=solve(s0,variant,cap,stat); print(which,variant,'splits',stat[0],time.time()-t)
    except Cap: print(which,variant,'CAP',cap,time.time()-t)
