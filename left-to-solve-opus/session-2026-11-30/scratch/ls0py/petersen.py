import itertools
# Petersen: outer i -> i+1, inner i -> i+2, spoke i
V=[(b,i) for b in (0,1) for i in range(5)]
E=[]
for i in range(5):
    E.append(((0,i),(0,(i+1)%5)))
    E.append(((1,i),(1,(i+2)%5)))
    E.append(((0,i),(1,i)))
idx={v:k for k,v in enumerate(V)}
E=[(idx[a],idx[b]) for a,b in E]
def is_tree(S):
    S=set(S)
    if not S: return False
    es=[e for e in E if e[0] in S and e[1] in S]
    if len(es)!=len(S)-1: return False
    # connected
    adj={v:[] for v in S}
    for a,b in es: adj[a].append(b); adj[b].append(a)
    st=[next(iter(S))]; seen=set(st)
    while st:
        x=st.pop()
        for y in adj[x]:
            if y not in seen: seen.add(y); st.append(y)
    return len(seen)==len(S)
# partitions of 10 vertices into n parts each inducing a tree; record multigraph of crossing edges (no loops: induced edges exactly the tree)
from collections import Counter
def partitions(n):
    # assign labels with canonical ordering
    res=[]
    def rec(i,lab,k):
        if i==10:
            if k==n: res.append(tuple(lab))
            return
        for c in range(min(k+1,n)):
            lab.append(c); rec(i+1,lab,max(k,c+1)); lab.pop()
    rec(0,[],0)
    return res
for n in range(2,6):
    found=Counter()
    for lab in partitions(n):
        parts=[[v for v in range(10) if lab[v]==c] for c in range(n)]
        if all(is_tree(P) for P in parts):
            mult=Counter()
            for a,b in E:
                if lab[a]!=lab[b]:
                    mult[tuple(sorted((lab[a],lab[b])))]+=1
            found[tuple(sorted(mult.values()))]+=1
    print(n, dict(found))
