import sys
p=int(sys.argv[1])
pts=[(a,b) for a in range(p) for b in range(p)]
def sub(x,y): return ((x[0]-y[0])%p,(x[1]-y[1])%p)
count=0; bad=0
# WLOG translate so (0,0) in S; Sidon property & missing differences are translation invariant
def rec(S, diffs, start):
    global count, bad
    if len(S)==p:
        count+=1
        miss={(0,0)}|{t for t in pts if t not in diffs}
        # subgroup check: closed under addition, size p
        ok = len(miss)==p and all(((a[0]+b[0])%p,(a[1]+b[1])%p) in miss for a in miss for b in miss)
        if not ok:
            bad+=1
            if bad<5: print("COUNTEREX", S, sorted(miss))
        return
    for i in range(start,len(pts)):
        x=pts[i]
        nd=[]
        okk=True
        for y in S:
            d1=sub(x,y); d2=sub(y,x)
            if d1 in diffs or d2 in diffs or d1==d2 or d1 in nd or d2 in nd:
                okk=False;break
            nd.append(d1); nd.append(d2)
        if not okk: continue
        rec(S+[x], diffs|set(nd), i+1)
rec([(0,0)], set(), 1)
print("p",p,"sidon sets containing 0:",count,"bad:",bad)
