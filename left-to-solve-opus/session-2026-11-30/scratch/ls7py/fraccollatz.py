from fractions import Fraction as F
import math, random
def step(x):
    fr = x - math.floor(x)
    return x/2 if fr < F(1,2) else (3*x+1)/2
cyc = [1, 2, 4, 7, 11, 18, 9, 4, 7, 3, 5, 9, 4, 7, 11, 18, 9, 4, 7, 3, 6, 3, 1, 2, 4, 7, 3, 6, 3]
random.seed(1)
res = {}
for trial in range(300):
    x = F(-random.randint(1,10**6), random.randint(1,1000)*2+1)  # odd denominators
    x0=x
    seen = {}
    outcome=None
    for n in range(3000):
        if x in seen:
            per = n - seen[x]
            outcome = ('cycle', per, float(x), min(0,0))
            break
        seen[x]=n
        x = step(x)
        if abs(x) < F(1,10**30): outcome=('zero',n); break
    if outcome is None: outcome=('none', float(x))
    key = outcome[0] if outcome[0]!='cycle' else ('cycle',outcome[1])
    res.setdefault(key, []).append((x0, outcome))
for k,v in res.items(): print(k, len(v), v[0])
