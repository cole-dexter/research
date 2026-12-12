"""Finite certificates for the case R1.H3.R1.H3.R1.H2 of R(4,5).

Run with python3 exactcaps.py. Each mask encodes a subset of the fixed
12-vertex block, using bit i for vertex i. See partial.md for the
common-neighbor and common-nonneighbor bounds used to sum inequalities.
"""

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled.")

from itertools import combinations
W=0x18c64803c00a544a0
I=range(12)
E=[(1<<i)|(1<<j) for i,j in combinations(I,2) if W>>(j*(j-1)//2+i)&1]
N=[sum(e-(1<<i) for e in E if e>>i&1) for i in I]
A=[x for x in range(4096) if not any(x&e==e for e in E)]
T=[x for x in A if x.bit_count()==3]
Q=[x for x in A if x.bit_count()==4]
M=[x for x in range(4096) if all(x&i for i in Q)]
assert len(T)==68 and len(Q)==34 and len(M)==1926
extensions={t:sum(1<<i for i in I if not ((N[i]|1<<i)&t)) for t in T}
assert all(e in E for e in extensions.values())
w={e:3 if e in [33,18,132,72] else 1 if e>=1024 and not (e&255) else 2 for e in E}
w2={e:1 if w[e]==1 else 2 for e in E}
assert sum(w.values())==40 and sum(w2.values())==36
assert {259,704,1048,2084}<=set(T)
for m in M:
 edge={e for e in E if e&m==e}
 missing={t for t in T if t&m==0}
 assert len(missing)+sum(w[e] for e in edge)>=14
 assert 2*(12-m.bit_count())+sum(w2[e] for e in edge)+len(missing&{259,704,1048,2084})>=20
print("Masks hitting all independent four-sets:", len(M))
print("Distinct independent triples missed, lower bound:", 12*14-3*sum(w.values()))
print("Cross edges, upper bound:", 144-(12*20-3*sum(w2.values())-4)//2)

wI = {}
wE = {33: 14, 129: 5, 18: 14, 66: 5, 12: 5, 132: 14, 72: 14, 48: 5}
wB = {260: 1, 264: 1, 528: 1, 544: 1, 768: 10, 1025: 1, 1152: 1, 2050: 1, 2112: 1, 3072: 10}
wT = {7: 16, 11: 16, 25: 16, 38: 16, 100: 16, 152: 16, 208: 16, 224: 16, 259: 22, 261: 17, 262: 15, 265: 15, 266: 17, 273: 27, 276: 36, 290: 27, 296: 36, 532: 36, 552: 36, 580: 27, 592: 17, 608: 15, 648: 27, 656: 15, 672: 17, 704: 22, 772: 27, 776: 27, 784: 27, 800: 27, 1033: 15, 1034: 27, 1041: 17, 1048: 22, 1089: 36, 1104: 27, 1154: 36, 1160: 17, 1168: 15, 2053: 27, 2054: 15, 2082: 17, 2084: 22, 2113: 36, 2116: 17, 2144: 15, 2178: 36, 2208: 27, 3073: 27, 3074: 27, 3136: 27, 3200: 27}
assert all(v >= 0 for weights in (w,w2,wE,wB,wT) for v in weights.values())
assert not wI and set(wE)<=set(E) and set(wT)<=set(T)
assert all(k in A and k.bit_count()==2 for k in wB)
for m in M:
 cost=sum(53+wE.get(e,0) for e in E if m&e==e)+sum(c for k,c in (wT|wB).items() if m&k==0)
 assert cost>=350
def cap(k):return 8-sum(not ((N[i]|1<<i)&k)for i in I)
bnd=12*350-3*sum(wE.values())-sum(wT.values())-sum(c*cap(k)for k,c in wB.items())
assert bnd>53*50
print('Triangles using two fixed vertices, lower bound:', (bnd+52)//53)
