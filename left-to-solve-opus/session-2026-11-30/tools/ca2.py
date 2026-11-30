import numpy as np, sys
def run(code,T):
    W=T+3; N=2*W+1
    g=np.zeros((N,N),dtype=np.int64); g[W,W]=1
    hist=[g.copy()]
    bg=0
    for t in range(T):
        p=np.pad(g,1,constant_values=bg)
        s=p[2:,1:-1]+p[:-2,1:-1]+p[1:-1,2:]+p[1:-1,:-2]
        idx=g+2*s
        g=((code>>idx)&1).astype(np.int64)
        bg=(code>>(bg+2*4*bg))&1
        hist.append(g.copy())
    return hist,W
for code in []:
    h,W=run(code,80)
    # x-axis right: cells (k,0) k=0..n ; using index [W+i, W+j]? cell code t i j with (i,0): i along first axis
    rows=[]
    for n in range(0,40):
        rows.append(''.join(str(h[n][W+k,W]) for k in range(n+1)))
    print('code',code); [print(n,r) for n,r in enumerate(rows[:24])]
import sys
code=int(sys.argv[1]); t=int(sys.argv[2])
h,W=run(code,t)
g=h[t]
for i in range(W-t-1,W+t+2):
    print(''.join('#' if g[i,j] else '.' for j in range(W-t-1,W+t+2)))
