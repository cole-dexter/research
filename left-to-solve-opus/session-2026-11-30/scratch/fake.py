import sys
def cf(b,e):
    s=1;k=e
    while k>0:
        s+= b**k - b**(k-1); k-=3
    return s
B=int(sys.argv[1]); E=int(sys.argv[2])
sols=[]
vals={}
for b in range(2,B+1):
    for e in range(2,E+1):
        vals[(b,e)]=(b**e,cf(b,e))
keys=list(vals)
for i,(b1,e1) in enumerate(keys):
    q1,c1=vals[(b1,e1)]
    for (b2,e2) in keys:
        if b2<=b1: continue
        q2,c2=vals[(b2,e2)]
        Q=q1*q2; c=c1*c2; d=Q-c
        if (2*(Q-1))%d==0:
            X=2*(Q-1)//d
            sols.append((b1,e1,b2,e2,X))
odd=[x for x in sols if x[4]%2]
print(len(sols),"odd:",odd[:50])
# classify even ones
from collections import Counter
print(Counter((x[1],x[3]) for x in sols).most_common(20))
print([x for x in sols if not (x[2]==x[0]**3)][:40])
