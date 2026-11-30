import sys
sys.setrecursionlimit(10000)
n=int(sys.argv[1])
target=tuple(reversed(range(n)))
best=[-1,None]
def tri_count(word):
    L=len(word); cnt=0
    for gap in range(n-1):
        closers=[j for j,(s,w) in enumerate(word) if s<=gap and gap+1<s+w]
        for a,b in zip(closers,closers[1:]):
            t=sum(1 for j in range(a+1,b) if word[j][0]==gap+1 or word[j][0]+word[j][1]==gap+1)
            if t==1: cnt+=1
    return cnt
from functools import lru_cache
count=[0]
def dfs(order,word,simple_only):
    if order==target:
        count[0]+=1
        c=tri_count(word)
        if c>best[0]: best[0]=c; best[1]=list(word)
        return
    for s in range(n-1):
        for w in range(2, n-s+1):
            blk=order[s:s+w]
            if all(blk[i]<blk[i+1] for i in range(w-1)):
                if simple_only and w>2: break
                new=order[:s]+tuple(reversed(blk))+order[s+w:]
                word.append((s,w)); dfs(new,word,simple_only); word.pop()
            else: break
simple = len(sys.argv)>2 and sys.argv[2]=='simple'
dfs(tuple(range(n)),[],simple)
print("n",n,"words",count[0],"max triangles",best[0],best[1])
print("bound", n*(n-2)//3 - n//6)
