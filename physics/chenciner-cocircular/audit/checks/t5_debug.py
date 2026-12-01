import numpy as np
exec(open('t5_lemma1.py').read().split("v8=vm=v9")[0])
rng=np.random.default_rng(11); bad=[]
for it in range(120000):
    phi,lat=mk(); st=rng.bit_generator.state
    t=10**rng.uniform(-3,2) if rng.uniform()<0.9 else 0.0; s=10**rng.uniform(-3,2); h=s*10**rng.uniform(-2,2)
    if t>0:
        lhs=min(s,h)*phi(t)+lat(t+h,h,0); rhs=lat(t,s,0)
        if rhs>0 and (lhs-rhs)/rhs>1e-12:
            # brute force recomputation
            jj=np.arange(0,2000000); bl=min(s,h)*phi(t)+h*phi(t+h+jj*h).sum(); br=s*phi(t+jj*s).sum()
            bad.append((it,t,s,h,lhs,rhs,bl,br))
    for _ in range(8): rng.uniform()  # keep going (stream differs from the main test; fine)
    if len(bad)>=6: break
for b in bad: print(b)
