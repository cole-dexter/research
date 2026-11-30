import sys
p=int(sys.argv[1])
pts=[(a,b) for a in range(p) for b in range(p)]
idx={q:i for i,q in enumerate(pts)}
def sub(x,y): return ((x[0]-y[0])%p,(x[1]-y[1])%p)
count=0; bad=0
base=[(0,0),(1,0),(0,1)]
diffs=set()
for i in range(3):
    for j in range(3):
        if i!=j: diffs.add(sub(base[i],base[j]))
assert len(diffs)==6
cands=[q for q in pts if q not in base]
def rec(S, diffs, start):
    global count, bad
    if len(S)==p:
        count+=1
        miss={(0,0)}|{t for t in pts if t not in diffs}
        ok = len(miss)==p and all(((a[0]+b[0])%p,(a[1]+b[1])%p) in miss for a in miss for b in miss)
        if not ok:
            bad+=1
            if bad<5: print("COUNTEREX", S, sorted(miss), flush=True)
        return
    for i in range(start,len(cands)):
        x=cands[i]
        nd=[]
        okk=True
        for y in S:
            d1=sub(x,y); d2=((-d1[0])%p,(-d1[1])%p)
            if d1 in diffs or d2 in diffs or d1==d2 or d1 in nd or d2 in nd:
                okk=False;break
            nd.append(d1); nd.append(d2)
        if not okk: continue
        rec(S+[x], diffs|set(nd), i+1)
rec(base, diffs, 0)
print("p",p,"normalized sidon sets:",count,"bad:",bad, flush=True)
