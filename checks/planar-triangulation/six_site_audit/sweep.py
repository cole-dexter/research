"""Independent sweep transitions obtained from all 720 positional permutations."""
from itertools import permutations
from functools import cache
from collections import Counter
identity=tuple(range(6))
events=[]
for w in permutations(identity):
    if sum(w[i]>w[j] for i in range(6) for j in range(i+1,6))<2:continue
    blocks=[]
    for pos in w:
        if not blocks or pos!=blocks[-1][-1]-1:blocks.append([])
        blocks[-1].append(pos)
    if any(len(b)>3 for b in blocks):continue
    if [p for b in blocks for p in reversed(b)]!=list(identity):continue
    events.append((w,blocks))
@cache
def hist(o,b):
    if o==identity[::-1]:return Counter({b.bit_count():1})
    out=Counter()
    for perm,bs in events:
        if any(o[p]<=o[q] for block in bs for p,q in zip(block,block[1:])):continue
        mask=b
        for k in set(bs[0]+bs[-1]):mask|=1<<o[k]
        out.update(hist(tuple(o[k] for k in perm),mask))
    return out
print(len(events),"possible non-simple reversal patterns",hist(identity,33))
assert hist(identity,33)=={5:28,6:28}
