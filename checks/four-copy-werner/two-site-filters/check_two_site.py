"""Exact cubic identity for finite two-site filtering of the twirled first-zero profile.

Use Python 3 without third-party packages. The 16 sector identities are cubic
polynomials in t. Equality at four distinct rational arguments proves each one.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import prod

# First entry is the eigenvalue on I-P, second is the eigenvalue on P.
LOCAL = {
    "+": (Q(1, 12), Q(1, 3)), "-": (Q(1, 6), -Q(1, 3)),
    "U": (Q(1, 12), Q(1, 3)), "H": (Q(1), -Q(1, 2)), "S": (Q(1, 24), Q(2, 3)), "Z": (Q(1, 8), Q(0)),
}


def weights(t):
    """All eight coefficients are polynomials of degree at most three."""
    e = 1 - 2*t
    f = 3*t - 1
    return {
        "P01": Q(9, 56)*e*(15*t*t - 4*t + 2),
        "P12": Q(9, 112)*e*f*(19*t - 2),
        "--++": Q(54, 7)*e*f*(75*t - 2),
        "+-++": Q(36, 7)*e*f*(99*t + 1),
        "++--": Q(36, 7)*e*(4-3*t)*f,
        "HHHS": Q(16, 231)*e*f*(111*t - 1),
        "HHSZ": Q(8, 7)*f*(165*t*t - 82*t + 5),
        "HSHH": Q(8, 231)*e*f*(9*t+2),
    }


def atom(tag, bits):
    a,b,c,d = bits
    if tag.startswith("P"):
        return Q((a+b,c+d) == (int(tag[1]),int(tag[2])))
    # Independent symmetrization of output and input copies.
    total = Q(0)
    for output in ((a,b),(b,a)):
        for inputs in ((c,d),(d,c)):
            total += prod(LOCAL[label][bit] for label,bit in zip(tag,output+inputs))
    return total / 4


def check():
    for t in (Q(0), Q(1,3), Q(3,7), Q(1,2)):
        coefficients = weights(t)
        for bits in product((0,1),repeat=4):
            a,b,c,d = bits
            actual = (1-3*t*a)*(1-3*t*b)*[(6*t-2)/64,Q(1,8),0][c+d]
            decomposition = sum(v*atom(tag,bits) for tag,v in coefficients.items())
            assert actual == decomposition, (t,bits,actual,decomposition)
        if t >= Q(3,7):
            assert min(coefficients.values()) >= 0
    # The increasing quadratic governing the left end is positive at 3/7.
    t = Q(3,7)
    assert 165*t*t-82*t+5 == Q(8,49)
    assert 330*t-82 > 0
    print("All 16 cubic identities verified at four rational points.")


# The first-sharp-contact certificate uses only the following support pairs.
# The positive rational weights are recovered by exact row reduction.
SHARP_SUPPORT = """
P00 --++
P00 +-++
P00 HHHS
P01 +---
P01 +-+-
P01 HHHZ
P10 --+-
P10 +---
P10 +-+-
P11 +-++
P12 HHZZ
P12 HHUU
P12 HZZZ
P12 HZZU
P12 HUHU
P12 HUZU
--+- HSHH
--++ HHHZ
--++ HHZZ
--++ HZZZ
--++ HUZU
--++ ZUHU
+--- HSHZ
+--- HSHU
+--- HSZZ
+-+- HSHH
+-++ HHZZ
+-++ HUHU
+-++ HUZU
+-++ ZUHU
++-- HUHH
++-- ZZHZ
++-- ZUHZ
++-- ZUHU
++-- UUHU
HHHS HHHZ
HHHS HHZZ
HHHS HZHH
HHHS HUHU
HHHS HUZU
HHHS ZUHU
HHHZ HSHH
HHSZ HHZZ
HHSZ HHZU
"""


def admissible(tag):
    """Verify that the local atom is one of the proved block-positive forms."""
    if tag.startswith("P"):
        return len(tag) == 3 and all(d in "012" for d in tag[1:])
    if len(tag) != 4:
        return False
    return (all(c in "+-" for c in tag)
            or (all(c in "HSZU" for c in tag)
                and 1 <= tag.count("H") <= 3 and tag.count("S") <= 1))


def positive_solution(rows):
    """Independently verify consistency and positivity of the overdetermined system."""
    original = [row.copy() for row in rows]
    size = len(rows[0]) - 1
    for j in range(size):
        pivot = next(i for i in range(j, len(rows)) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        scale = rows[j][j]
        rows[j] = [x/scale for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                coeff = row[j]
                rows[i] = [x - coeff*y for x,y in zip(row, rows[j])]
    values = [rows[j][-1] for j in range(size)]
    assert all(x > 0 for x in values)
    assert all(sum(x*y for x,y in zip(row[:-1], values)) == row[-1] for row in original)
    return values


def sharp_countermodel():
    s = Q(499,1000)
    g = (1-2*s)*(1-s)**3
    p = (1-g)/(3*s)
    z = 1/(3*p)
    assert p == Q(1001752001,1500000000) and z == Q(500000000,1001752001)
    assert s < z < Q(1,2)
    assert 1-3*p/2 == -Q(1752001,1000000000)

    tags = [tuple(line.split()) for line in SHARP_SUPPORT.strip().splitlines()]
    assert len(tags) == 44 and all(admissible(t) for pair in tags for t in pair)
    # A representative bit pattern for each separately symmetrized local sector.
    classes = list(product(range(3),repeat=2))
    bits = {(i,j):tuple(int(k<i) for k in range(2))+tuple(int(k<j) for k in range(2))
            for i,j in classes}
    evals = {(tag, ij):atom(tag, bits[ij]) for pair in tags for tag in pair for ij in classes}
    rows = []
    for ij, kl in combinations_with_replacement(classes,2):
        i,j = ij
        k,l = kl
        rhs = ((1-3*s)**(i+k)-g) * [4*(1-p)/p,8,0,0,0][j+l]
        entries = [(evals[u,ij]*evals[v,kl]+evals[v,ij]*evals[u,kl])/2 for u,v in tags]
        rows.append(entries+[rhs])
    positive_solution(rows)
    print("First sharp contact: all 45 matching-sector identities verified with 44 positive rational weights.")


if __name__ == "__main__":
    check()
    sharp_countermodel()
