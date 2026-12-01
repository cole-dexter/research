import numpy as np, json, sys, time
from pipe import *
res = {}
ns = [0,1,2,3,4,6,10]
for Re in [1e2,1e3,1e4,1e5,1e6]:
    amax = min(2*np.sqrt(Re), 10 if Re>=1e6 else 30)
    als = np.unique(np.concatenate([np.array([0.1,0.3,1,3,10,30,100,300,1000,3000])/Re,
                                    [0.01,0.02,0.05,0.1,0.2,0.5,1,2,5,10,20,30]]))
    als = als[als<=amax*1.0001]
    for al in als:
        N = int(60 + 2.6*(al*Re)**(1/3)); N += (N+1)%2; N=min(N,641)
        row=[]
        for n in ns:
            w = lead(Re, al, n, N)[0]
            row.append((w.real, w.imag))
        res[f"{Re:g},{al:.6g}"]=row
        gr=[x[0] for x in row]; i=int(np.argmax(gr))
        print(f"Re={Re:g} al={al:<10.4g} k=alRe={al*Re:<9.3g} N={N} max growth={gr[i]:.6e} (n={ns[i]}) Re*growth={Re*gr[i]:.4f} c_r={-row[i][1]/al:.4f} | per n: "+" ".join(f"{g:.3e}" for g in gr), flush=True)
json.dump(res, open("scan.json","w"))
