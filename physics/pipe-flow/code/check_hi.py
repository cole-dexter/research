import numpy as np, time, sys
from pipe import *
# Meseguer-Trefethen 2003 reference values (their tables), growth rate of least stable mode at alpha=1:
# Re=1e4? we just test self-convergence and both formulations.
for Re, al, n, Ns in [(1e4,1,1,(81,121)), (1e5,1,1,(161,241)), (1e6,1,1,(321,481)), (1e6,1,0,(321,481))]:
    for N in Ns:
        t=time.time(); w=lead(Re,al,n,N)[:3]; t1=time.time()-t
        out=f"Re={Re:g} al={al} n={n} N={N} prim {w[0]:.10f} {w[1]:.8f} ({t1:.0f}s)"
        if n!=0:
            t=time.time(); w2=lead(Re,al,n,N,cwz)[:2]; out+=f" | cwz {w2[0]:.10f} ({time.time()-t:.0f}s)"
        print(out, flush=True)
