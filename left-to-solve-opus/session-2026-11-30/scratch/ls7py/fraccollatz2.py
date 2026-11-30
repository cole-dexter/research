import math, random
from fractions import Fraction as F
def step(x):
    fr = x - math.floor(x)
    return x/2 if fr < 0.5 else (3*x+1)/2
random.seed(2)
out={}
for t in range(20000):
    x = random.uniform(-10000, 0)
    for n in range(5000):
        x = step(x)
    fl = tuple(math.floor(x) for x in [x])
    # record floors over next 60 steps
    seq=[]
    y=x
    for n in range(58):
        seq.append(math.floor(y)); y=step(y)
    key = 'zero' if abs(x)<1e-6 else tuple(seq[:29])
    out[key]=out.get(key,0)+1
for k,v in sorted(out.items(), key=lambda kv:-kv[1])[:10]: print(v,k)
