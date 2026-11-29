"""Exact little-order monomer-dimer coefficients on a triangular board."""
# Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
from functools import lru_cache
from math import comb
from pathlib import Path
import subprocess
import sys


def counts(side, order):
    # Down and up unit triangles, in integer lattice coordinates.
    neighbors = {}
    for x in range(side):
        for y in range(side-x):
            neighbors[(0,x,y)] = []
    edges = []
    for x in range(side-1):
        for y in range(side-1-x):
            d = (1,x,y)
            neighbors[d] = [(0,x,y),(0,x+1,y),(0,x,y+1)]
            for u in neighbors[d]:
                neighbors[u].append(d)
                edges.append((d,u))

    @lru_cache(None)
    def ratio(v, excluded, depth):
        # Z(G-v) / Z(G), truncated through degree depth.
        ans = [1]
        if depth:
            others = [ratio(w, excluded | {v}, depth-1)
                      for w in neighbors[v] if w not in excluded]
            s = [sum(a[i] for a in others) for i in range(depth)]
            for j in range(1,depth+1):
                ans.append(-sum(s[i]*ans[j-1-i] for i in range(j)))
        return tuple(ans)

    logder = [0]*order
    for d,u in edges:
        a = ratio(d,frozenset(),order-1)
        b = ratio(u,frozenset({d}),order-1)
        for j in range(order):
            logder[j] += sum(a[i]*b[j-i] for i in range(j+1))
    ans = [1]
    for j in range(1,order+1):
        dividend = sum(ans[i]*logder[j-1-i] for i in range(j))
        a, rem = divmod(dividend,j)
        assert not rem
        ans.append(a)
    return ans


def conjectured(n):
    m = 3*comb(n,2)
    f5 = 3*(n-3)*(n+3)*(27*n**8-135*n**7-387*n**6+2835*n**5-168*n**4-18732*n**3+19568*n**2+36992*n-56320)
    f6 = (16*comb(m,6)-48*(n-1)**2*comb(m-2,4)-131088+61472*n-41206*n**3+69420*n**2-90*n**6-918*n**7+153*n**8-10851*n**4+9828*n**5)
    assert f5%1280==0 and f6%16==0
    return f5//1280, f6//16



# Coefficients by span, as in the paper's final table.
SPANS = ((3,), (9,6), (27,54,6), (81,342,120),
         (243,1890,1350,60), (729,9774,11850,1464))


def from_spans(n):
    signed = [0]
    for j, row in enumerate(SPANS,1):
        q = sum(a*comb(n-b,2) for b,a in enumerate(row) if n-b>=2)
        signed.append(q if j%2 else -q)
    matchings = [1]
    for k in range(1,7):
        value, rem = divmod(sum(signed[j]*matchings[k-j] for j in range(1,k+1)),k)
        assert rem==0
        matchings.append(value)
    return matchings


def main(binary):
    rows = subprocess.check_output([str(Path(binary).resolve())],text=True).splitlines()
    assert len(rows)==18
    for n,line in enumerate(rows,1):
        side,*reference = map(int,line.split())
        assert side==n
        result = counts(n,6)
        assert result==reference==from_spans(n), (n,result,reference)
        if n>=3:
            assert tuple(result[5:])==conjectured(n)
    print('All 126 matching counts agree through side 18. Both formulas agree at every side 3 through 18.')


if __name__ == '__main__':
    if len(sys.argv)!=2:
        raise SystemExit('usage: python3 verify.py PATH_TO_COMPILED_ROW_TRANSFER')
    main(sys.argv[1])
