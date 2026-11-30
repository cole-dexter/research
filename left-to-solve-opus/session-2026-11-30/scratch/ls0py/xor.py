import itertools, sys, time
def maxclique(adj,N):
    best=[0]
    order=list(range(N))
    def expand(R,P,size):
        # simple greedy coloring bound
        if P==0:
            if size>best[0]: best[0]=size
            return
        # coloring bound
        Q=P; colors=[]; verts=[]
        col=0
        U=P
        while U:
            col+=1
            Qc=U
            while Qc:
                v=(Qc&-Qc).bit_length()-1
                Qc&=~(1<<v); Qc&=~adj[v]
                U&=~(1<<v)
                verts.append(v); colors.append(col)
        for i in range(len(verts)-1,-1,-1):
            if size+colors[i]<=best[0]: return
            v=verts[i]
            expand(R|(1<<v),P&adj[v],size+1)
            P&=~(1<<v)
    expand(0,(1<<N)-1,0)
    return best[0]
def run(n,k):
    S=[frozenset(c) for c in itertools.combinations(range(n),k)]
    V=[(a,b) for a in S for b in S]
    N=len(V)
    adj=[0]*N
    for i,(a,b) in enumerate(V):
        m=0
        for j,(c,d) in enumerate(V):
            if i==j: continue
            da=not (a&c); db=not (b&d)
            if da!=db: m|=1<<j
        adj[i]=m
    t=time.time()
    w=maxclique(adj,N)
    import math
    pred=n//k+(math.comb(2*k,k)*k//2-k)
    print(n,k,"omega",w,"pred",pred,"time",round(time.time()-t,1)); sys.stdout.flush()
for n in range(int(sys.argv[1]),int(sys.argv[2])+1): run(n,2)
