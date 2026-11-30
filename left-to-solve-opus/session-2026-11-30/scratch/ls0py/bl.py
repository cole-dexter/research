import itertools, sys
def run(n):
    G=[(a,b) for a in range(n) for b in range(n)]
    nz=[g for g in G if g!=(0,0)]
    idx={g:i for i,g in enumerate(G)}
    add=[[idx[((a+c)%n,(b+d)%n)] for (c,d) in G] for (a,b) in G]
    for t in range(0,n):
        L=n-1+t
        target=n*(t+1)-1
        best=[10**9]
        # DFS over multisets (nondecreasing indices), maintain sumset bitmask incl 0 marker for "empty"
        # S = set of subsequence sums including empty sum 0 -> zero-free iff new sums never hit 0 except empty
        def rec(start,depth,S):
            # S: set of reachable sums including empty (bitmask over G indices); zero-free maintained
            if depth==L:
                cnt=bin(S).count('1')-1  # exclude empty sum 0 (0 not reachable nonempty)
                if cnt<best[0]: best[0]=cnt
                if cnt<target: print("COUNTEREX n",n,"t",t,cnt,target)
                return
            for gi in range(start,len(nz)):
                g=idx[nz[gi]]
                # new sums: S + g
                T=0; s=S
                while s:
                    v=(s&-s).bit_length()-1; s&=s-1
                    T|=1<<add[v][g]
                if T&1: continue  # hits 0 -> not zero-free
                rec(gi,depth+1,S|T)
        rec(0,0,1)
        print(n,t,"min",best[0],"target",target); sys.stdout.flush()
for n in range(2,int(sys.argv[1])+1): run(n)
