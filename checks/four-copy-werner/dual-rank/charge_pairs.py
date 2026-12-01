"""Exact two-charge bounds and a three-charge PPT obstruction.

Place fixed_charge.py and pair_rays.json next to this file, then run
python3 charge_pairs.py. Only the Python standard library is required.
"""
import json
from fractions import Fraction as F
from itertools import product
from math import isqrt, lcm
from pathlib import Path
from fixed_charge import INDEX, WORDS, physical_label, orbit_key


def group_for(charges):
    charge_set = set(charges)
    return [(a,b,c,d) for a,b,c,d in product(range(3), repeat=4)
            if (a*d-b*c) % 3 and
            {((a*x+b*y)%3, (c*x+d*y)%3) for x,y in charge_set} == charge_set]


def orbit(u, v, group):
    return orbit_key(physical_label(u, v, (0, 0)), group)


def h(u, v, charge):
    return F(-1, 2)**physical_label(u, v, charge).count((0, 0))


def ray_value(a, b, partners, phases):
    # 54 times the PT expectation on the ray z = a + i sqrt(3) b.
    total = 0
    for x, (y, phase) in enumerate(zip(partners, phases)):
        real = a[x]*a[y] + 3*b[x]*b[y]
        cross = a[x]*b[y] - b[x]*a[y]
        total += (2,-1,-1)[phase]*real + (0,-3,3)[phase]*cross
    return total


def check_pair(charges, bound, raw, number_of_orbits):
    group = group_for(charges)
    rays = [(F(weight), a, b) for weight, a, b in raw]
    assert all(weight > 0 and len(a)==len(b)==27 for weight,a,b in rays)
    slacks = {}
    for u in WORDS:
        partners = [INDEX[tuple((k-x)%3 for k,x in zip(u,w))] for w in WORDS]
        for v in WORDS:
            phases = [sum(vi*(x-y) for vi,x,y in zip(v,w,WORDS[j]))%3
                      for w,j in zip(WORDS,partners)]
            key = orbit(u,v,group)
            ppt = sum(w*ray_value(a,b,partners,phases)/54 for w,a,b in rays)
            value = sum(h(u,v,q) for q in charges)/2
            slacks[key] = slacks.get(key,0) + value-bound-ppt
    assert len(slacks)==number_of_orbits
    assert min(slacks.values())>=0, min(slacks.values())
    print(f"{charges}: average >= {bound} on PPT; checked {len(slacks)} orbits.")


def psd_rank(matrix):
    """Exact symmetric elimination, permitting zero pivots only on zero rows."""
    n = len(matrix)
    rank = 0
    for i in range(n):
        pivot = matrix[i][i]
        if not pivot:
            assert all(x==0 for x in matrix[i][i:])
            continue
        assert pivot > 0
        rank += 1
        for j in range(i+1,n):
            if matrix[j][i]:
                coefficient = matrix[j][i]/pivot
                for k in range(i+1,n):
                    matrix[j][k] -= coefficient*matrix[i][k]
    return rank


def check_triple_obstruction(probes, expected, rank, ccnr_pass):
    group = group_for([(1,0)])
    total = sum(n for u,v,n in probes)
    masses = {orbit(u,v,group):F(n,total) for u,v,n in probes}
    assert len(masses)==len(probes) and sum(masses.values())==1
    labels = {(u,v):orbit(u,v,group) for u,v in product(WORDS, repeat=2)}
    sizes = {key:list(labels.values()).count(key) for key in masses}
    probs = {uv:masses[key]/sizes[key] for uv,key in labels.items() if key in masses}
    q = [(0,0),(1,0),(2,0)]
    value = sum(p*sum(h(u,v,c)*w for c,w in zip(q,[1,1,4]))/6
                for (u,v),p in probs.items())
    assert value == expected
    # PT block with indices (x,-x). Its 27 simultaneous translates are identical.
    # Symmetry under v -> -v makes this block real.
    assert all(probs.get((u,tuple(-a%3 for a in v)))==p for (u,v),p in probs.items())
    matrix = [[F(0) for _ in WORDS] for _ in WORDS]
    for (u,v), p in probs.items():
        for i,x in enumerate(WORDS):
            y = tuple((k-a)%3 for k,a in zip(u,x))
            phase = sum(vi*(a-b) for vi,a,b in zip(v,x,y))%3
            matrix[i][INDEX[y]] += p*(3*(phase==0)-1)/54
    assert psd_rank(matrix)==rank
    # Normalize the symplectic Fourier transform so an atom has transform one.
    # Round each magnitude up/down to a millionth, with integer square roots.
    lo = 0
    hi = 0
    scale = 10**6
    denominator = 1
    for pr in probs.values():
        denominator = lcm(denominator,pr.denominator)
    atoms = [(u,v,int(pr*denominator)) for (u,v),pr in probs.items()]
    for a,b in product(WORDS, repeat=2):
        mass = [0,0,0]
        for u,v,weight in atoms:
            phase = sum(i*j-k*t for i,j,k,t in zip(a,v,b,u))%3
            mass[phase] += weight
        norm = sum(k*k for k in mass)-sum(mass[i]*mass[(i+1)%3] for i in range(3))
        root = isqrt(norm*scale**2)
        lo += root
        hi += root + int(root**2!=norm*scale**2)
    upper=F(hi,denominator*scale)
    lower=F(lo,denominator*scale)
    assert upper<27 if ccnr_pass else lower>27
    print(f"Three charges: PPT, block rank {rank}, expectation {value}, "
          f"Fourier norm in [{float(lower):.8f}, {float(upper):.8f}].")
    # The two opposite charges attain zero on x=y=the uniform residual vector.
    assert sum(h(u,(0,0,0),c) for u,c in product(WORDS,q[1:]))==0


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name('pair_rays.json').read_text())
    check_pair([(0,0),(1,0)], F(1,24), data['origin'],18)
    check_pair([(1,0),(2,0)], F(0), data['opposite'],14)
    check_pair([(1,0),(0,1)], F(1,16), data['independent'],34)
    old = [
        ((0,0,0),(0,0,0),1), ((0,0,1),(0,0,0),11),
        ((0,0,1),(0,0,1),26), ((0,1,1),(0,0,0),5),
        ((0,2,2),(0,0,0),2), ((1,1,2),(0,0,0),5),
    ]
    refined = [
        ((0,0,0),(0,0,0),1), ((0,0,1),(0,0,0),12),
        ((0,0,1),(0,0,1),27), ((0,0,1),(1,2,0),4),
        ((0,0,1),(1,2,1),6), ((0,1,1),(0,0,0),5),
        ((0,1,1),(1,0,2),4), ((0,2,2),(0,0,0),2),
        ((0,2,2),(1,0,2),1), ((1,1,2),(0,0,0),5),
    ]
    check_triple_obstruction(old, F(-9,1600), 9, False)
    check_triple_obstruction(refined, F(-9,2144), 20, True)
