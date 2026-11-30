import itertools, sys
def findclique(n,k,target):
    S=[frozenset(c) for c in itertools.combinations(range(n),k)]
    V=[(a,b) for a in S for b in S]
    N=len(V)
    adj=[0]*N
    for i,(a,b) in enumerate(V):
        m=0
        for j,(c,d) in enumerate(V):
            if i==j: continue
            if (not (a&c))!=(not (b&d)): m|=1<<j
        adj[i]=m
    res=[None]
    def expand(R,P,size):
        if res[0]: return
        if size>=target: res[0]=R; return
        U=P; verts=[]; colors=[]; col=0
        while U:
            col+=1; Qc=U
            while Qc:
                v=(Qc&-Qc).bit_length()-1
                Qc&=~(1<<v); Qc&=~adj[v]; U&=~(1<<v)
                verts.append(v); colors.append(col)
        for i in range(len(verts)-1,-1,-1):
            if size+colors[i]<target: return
            v=verts[i]
            expand(R|(1<<v),P&adj[v],size+1)
            if res[0]: return
            P&=~(1<<v)
    expand(0,(1<<N)-1,0)
    R=res[0]
    return [ (sorted(V[i][0]),sorted(V[i][1])) for i in range(N) if R>>i&1]
n=int(sys.argv[1]); t=int(sys.argv[2])
for v in findclique(n,2,t): print(v)
