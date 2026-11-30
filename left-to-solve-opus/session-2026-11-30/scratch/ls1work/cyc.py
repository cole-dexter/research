from math import gcd
from sympy import primefactors, divisors
def omega(d): return len(primefactors(d))
def edges_cyclic(N): return sum(omega(d) for d in divisors(N))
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
bad = []
for m in range(1, 41):
    for n in range(1, 41):
        N = m*n
        if N % 2 or N > 300: continue
        for r in range(1, m+1):
            if m > 1 and (gcd(r, m) != 1 or pow(r, n, m) != 1 % m): continue
            if m == 1 and r != 1: continue
            rp = [pow(r, b, m) if m > 1 else 0 for b in range(n)]
            elems = [(a, b) for a in range(m) for b in range(n)]
            mul = lambda x, y: ((x[0] + rp[x[1]]*y[0]) % m if m > 1 else 0, (x[1]+y[1]) % n)
            E = analyze(elems, mul, (0, 0)); Z = edges_cyclic(N)
            if E < Z: bad.append((m, n, r, E, Z)); print("COUNTER", m, n, r, E, Z, flush=True)
print("done; counterexamples:", bad[:5])
