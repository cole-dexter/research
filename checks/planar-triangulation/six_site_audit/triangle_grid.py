"""Enumerate the outer triangle first. Compare points using exact barycentric coordinates."""
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import reduce
from math import gcd

def area(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

G=list(product(range(8),repeat=2))
count=Counter()
classes=Counter()
for a,b,c in combinations(G,3):
    if min(a[0],b[0],c[0]) or min(a[1],b[1],c[1]):continue
    D=area(a,b,c)
    if D==0:continue
    if D<0:b,c=c,b;D=-D
    coords={}
    for p in G:
        xy=(area(b,c,p),area(c,a,p),area(a,b,p))
        if min(xy)>0:coords[p]=xy
    if len(coords)<3:continue
    for triple in combinations(coords.keys(),3):
        six=(a,b,c,*triple)
        if len({x for x,y in six})!=5 or len({y for x,y in six})!=5:continue
        count['eligible']+=1
        four=False;wide=False
        for u,v in combinations(six,2):
            T=[area(u,v,p) for p in six]
            if T.count(0)>=4:four=True
            if len(set(T))==5 and max(T)-min(T)>7*reduce(gcd,T):wide=True
        if four:count['four']+=1
        if wide:continue
        count['narrow']+=1
        if four:count['narrow-four']+=1
        g=reduce(gcd,(v for p in triple for v in coords[p]),D)
        key=min(tuple(sorted(tuple(coords[p][i]//g for i in perm) for p in triple)) for perm in permutations(range(3)))
        classes[(D//g,key)]+=1
print(count)
print(classes)
assert count==dict(eligible=141480,narrow=184,four=4648,**{'narrow-four':144})
