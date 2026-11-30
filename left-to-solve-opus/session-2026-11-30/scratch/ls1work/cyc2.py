import itertools, sys
sys.path.insert(0,'/tmp/claude-0/wf/scratch/ls1work')
from sympy import primefactors, divisors
def omega(d): return len(primefactors(d))
def edges_cyclic(N): return sum(omega(d) for d in divisors(N))
def closure(gens, mul, e):
    G = {e}; frontier = [e]
    while frontier:
        nf = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in G: G.add(y); nf.append(y)
        frontier = nf
    return list(G)
def analyze(elems, mul, e):
    seen = set(); tot = 0
    for g in elems:
        pw = [e]; x = g
        while x != e:
            pw.append(x); x = mul(x, g)
        key = frozenset(pw)
        if key in seen: continue
        seen.add(key); tot += omega(len(pw))
    return tot
pm = lambda p, q: tuple(p[i] for i in q)  # (p*q)(i) = p(q(i))
def permgroup(gens):
    n = len(gens[0]); e = tuple(range(n))
    return closure(gens, pm, e), pm, e
S3 = permgroup([(1,0,2),(1,2,0)])
A4 = permgroup([(1,2,0,3),(1,0,3,2)])
S4 = permgroup([(1,0,2,3),(1,2,3,0)])
A5 = permgroup([(1,2,0,3,4),(1,2,3,4,0)])
# SL(2,3) as 2x2 matrices mod 3
def mm(a,b):
    return ((a[0]*b[0]+a[1]*b[2])%3,(a[0]*b[1]+a[1]*b[3])%3,(a[2]*b[0]+a[3]*b[2])%3,(a[2]*b[1]+a[3]*b[3])%3)
SL23 = (closure([(1,1,0,1),(1,0,1,1)], mm, (1,0,0,1)), mm, (1,0,0,1))
GL23 = (closure([(1,1,0,1),(1,0,1,1),(2,0,0,1)], mm, (1,0,0,1)), mm, (1,0,0,1))
def cyclic(k): return (list(range(k)), lambda a,b:(a+b)%k, 0)
def prod(G, H):
    (g, gm, ge), (h, hm, he) = G, H
    return ([(x,y) for x in g for y in h], lambda a,b:(gm(a[0],b[0]), hm(a[1],b[1])), (ge,he))
base = {"S3":S3,"A4":A4,"S4":S4,"A5":A5,"SL23":SL23,"GL23":GL23}
tests = []
for nm,G in base.items():
    for k in range(1, 13): tests.append((nm+"xZ%d"%k, prod(G, cyclic(k))))
tests += [("S3xS3", prod(S3,S3)), ("S3xA4", prod(S3,A4)), ("A4xA4", prod(A4,A4)), ("S3xS3xZ2", prod(prod(S3,S3),cyclic(2))), ("S3xS3xZ5", prod(prod(S3,S3),cyclic(5)))]
for nm, G in tests:
    N = len(G[0])
    if N % 2: continue
    E = analyze(*G); Z = edges_cyclic(N)
    flag = "COUNTER" if E < Z else ("EQUAL" if E == Z else "")
    print(nm, N, E, Z, flag)
