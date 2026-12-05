"""Exact small integer replays for the one-sided inequality on affinely related profiles."""
from fractions import Fraction
from itertools import product


def lower_faces(values):
    """Return slope -> all contact indices, retaining samples collinear with each edge."""
    vertices = []
    for k, v in enumerate(values):
        while len(vertices) >= 2:
            i, j = vertices[-2:]
            if (values[j]-values[i])*(k-j) < (v-values[j])*(j-i):
                break
            vertices.pop()
        vertices.append(k)
    faces = {}
    for i, j in zip(vertices, vertices[1:]):
        rise = values[j] - values[i]
        run = j - i
        faces[Fraction(rise,run)] = {k for k in range(i,j+1)
                                      if (values[k]-values[i])*run == (k-i)*rise}
    return faces


def discrepancy(a, b):
    n = len(a)-1
    cells = [{a[i]+b[k-i] for i in range(max(0,k-n),min(n,k)+1)}
             for k in range(2*n+1)]
    rhs = 0
    for profile in (a,b):
        missing = len(profile)-len(set.union(*lower_faces(profile).values()))
        rhs += 2*missing
    c = [min(s) for s in cells]
    output_missing = len(c)-len(set.union(*lower_faces(c).values()))
    ranks = 0
    for k in range(1,2*n):
        i, j = k//2, (k+1)//2
        for center in (a[i]+b[j], a[j]+b[i]):
            ranks += sum(w < center for w in cells[k])
    left, right = lower_faces(a), lower_faces(b)
    excess = 0
    for slope in left.keys() & right.keys():
        u, v = left[slope], right[slope]
        excess += len({i+j for i in u for j in v})-len(u)-len(v)+1
    assert output_missing == rhs//2-excess
    return ranks+output_missing-rhs,excess


def run():
    checked = 0
    for n in range(1,6):
        for a in product(range(-1,2), repeat=n+1):
            for numerator in (-4,-2,-1,0,1,2,4):
                twice_a = [2*v for v in a]
                b = [2*v+numerator*k+17 for k,v in enumerate(a)]
                phi, excess = discrepancy(twice_a,b)
                assert phi >= excess + (n if numerator else 0), (a,numerator,phi,excess)
                checked += 1
    a = [0,2,0,0,1,3,6,7]
    phi, excess = discrepancy(a,[v+2*k for k,v in enumerate(a)])
    assert excess==2 and phi>=excess+len(a)-1
    print(f"Checked {checked} signed integer and half-integer tilts.")
    print(f"Separate tied-slope example with interior defects: excess={excess}, Phi={phi}.")


if __name__ == '__main__':
    run()
