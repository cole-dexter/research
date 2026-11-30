import itertools, sys, time
sys.setrecursionlimit(10000)
d = int(sys.argv[1])
words = list(itertools.product((0,1,2), repeat=d))  # 2 = joker
def dist(u,v):
    return sum(1 for a,b in zip(u,v) if a!=2 and b!=2 and a!=b)
n=len(words)
adj=[0]*n
for i in range(n):
    for j in range(n):
        if i!=j:
            dd=dist(words[i],words[j])
            if 1<=dd<=2: adj[i]|=1<<j
best=[0, None]
def popcount(x): return bin(x).count('1')
# greedy coloring bound
def color_bound(P):
    # returns list of (vertex,color) ordering
    order=[]; col=0
    U=P
    while U:
        col+=1
        Q=U
        while Q:
            v=(Q & -Q).bit_length()-1
            Q&=~(1<<v); Q&=~adj[v]
            U&=~(1<<v)
            order.append((v,col))
    return order
def expand(R, Rsize, P):
    order=color_bound(P)
    for v,c in reversed(order):
        if Rsize + c <= best[0]: return
        newP = P & adj[v]
        if newP:
            expand(R|(1<<v), Rsize+1, newP)
        elif Rsize+1 > best[0]:
            best[0]=Rsize+1; best[1]=R|(1<<v)
            print("new best", best[0], flush=True)
        P &= ~(1<<v)
t=time.time()
# symmetry: WLOG first word all-joker? not necessarily present. Fix nothing.
expand(0,0,(1<<n)-1)
print("d",d,"max",best[0], time.time()-t)
S=[words[i] for i in range(n) if best[1]>>i&1]
print([''.join('01*'[x] for x in w) for w in S])
