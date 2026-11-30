from g52 import G
import math
from decimal import Decimal, getcontext
getcontext().prec=60
hits=[]
minabs=[]
for p in range(2,300001):
    # find root near q0 = sqrt(2/3) p^2 by Newton in floats then check integers nearby
    q=math.sqrt(2/3)*p*p
    for _ in range(60):
        g=G(p,q) if False else None
        break
    # evaluate sign change by integer bracketing
    lo=int(q)-3*p-10; hi=int(q)+3*p+10
    glo=G(p,lo); ghi=G(p,hi)
    if (glo>0)==(ghi>0):
        continue
    while hi-lo>1:
        mid=(lo+hi)//2
        gm=G(p,mid)
        if (gm>0)==(glo>0): lo=mid
        else: hi=mid
    for c in (lo,hi):
        if G(p,c)==0: hits.append((p,c))
print('hits',hits[:20],len(hits))
