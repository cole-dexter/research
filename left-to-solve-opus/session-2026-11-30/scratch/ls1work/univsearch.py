import numpy as np
M = 30000
table = set([(2,1,1,1,2),(2,1,1,2,3),(2,1,1,2,4),(3,1,1,1,3),(3,1,1,1,6),(3,1,1,3,3),(3,1,1,3,9),(3,1,1,6,9),
 (3,2,1,1,3),(3,2,1,1,6),(3,2,2,3,3),(5,1,1,2,5),(5,1,1,5,10),(5,2,1,2,5),(5,3,1,2,5),(5,4,1,2,5),(5,4,1,5,10),
 (7,1,1,2,7),(7,1,1,7,14),(7,2,1,2,7),(7,3,1,2,7),(101,98,1,2,101)])
primes = [p for p in range(2,120) if all(p%q for q in range(2,p))]
C = 120
sq = np.arange(0, int(M**0.5)+2)**2
found = []
for a in range(1, C+1):
  for b in range(a, C+1):
    r2 = np.zeros(M+1, dtype=bool)
    for u in sq[a*sq <= M]:
        vals = a*u + b*sq
        r2[vals[vals<=M]] = True
    for c in range(b, C+1):
        r = r2.copy()
        for w in sq[c*sq <= M][1:]:
            r[c*w:] |= r2[:M+1-c*w]
        for p in primes:
            if p > 4*c+5: break
            for l in range(1, p):
                if r[l::p].all():
                    found.append((p,l,a,b,c))
extra = [f for f in found if f not in table]
missing = [t for t in table if t not in found]
print("found", len(found)); print("extra", extra); print("missing", missing)
