import numpy as np, sys
from count_equilibria import survey, sample
rng=np.random.default_rng(5)
for lo,hi in [(-1.5,-1),(-1,-0.5),(-0.5,0),(0,0.3),(0.3,0.6),(0.6,1.0),(1.0,1.5)]:
    P,_=sample(20000,rng,0.5); al=10**rng.uniform(lo,hi,20000)
    r=survey(P,al,24); u,c=np.unique(r[:,0],return_counts=True)
    print("alpha in 10^[%.1f,%.1f]"%(lo,hi), dict(zip(u.tolist(),c.tolist())), "minima>=2:", int((r[:,1]>=2).sum()), flush=True)
