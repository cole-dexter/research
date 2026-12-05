"""Integer certificates for the reduced three-line directional estimate."""
from itertools import combinations

# Twelve row-pair multipliers (A rows first), then the two interior mass bounds.
CERTIFICATES = {
    (3,(0,1,2,3)): (24,6,2,18,24,0,0,22,24,0,24,24,4,32),
    (3,(0,1,2,4)): (24,19,0,5,11,24,13,24,3,0,21,24,0,30),
    (3,(0,1,2,5)): (24,24,0,0,18,24,6,24,12,12,24,24,4,60),
    (3,(0,2,3,4)): (24,24,0,24,24,0,0,24,24,0,24,24,16,72),
    (3,(0,2,4,6)): (24,24,0,24,24,6,24,18,12,24,12,24,28,36),
    (3,(0,3,4,5)): (24,24,0,24,24,0,0,24,24,0,24,24,16,72),
    (4,(0,1,2,3)): (24,12,0,12,18,24,6,24,24,0,24,24,28,36),
}


def possible_heights():
    cases = set()
    for d in (3,4):
        for tail in combinations(range(1,3*d+1),3):
            levels = (0,)+tail
            connected = {0}
            for _ in levels:
                connected.update(y for y in levels
                                 if any(abs(y-x) in (1,d-1,d) for x in connected))
            if len(connected) != 4:
                continue
            if all(any(x%d == j and (x+1 in levels or x+1-d in levels)
                       for x in levels) for j in range(d)):
                cases.add((d,levels))
    return cases


def verify(d, levels, weights):
    assert min(weights) >= 0 and len(weights) == 14
    beta, gamma = weights[-2:]
    target_a = (40,80,80,40)
    target_b = (60,120,60)
    a = [0,-beta,-beta,0]
    b = [0,-gamma,0]
    out = {}
    constant = 5*(beta+gamma)
    for i,x in enumerate(levels):
        for j,y in enumerate((0,1,d)):
            coefficient = weights[3*i+j]
            z = x+y
            factor = 1 if z in (0,levels[-1]+d) else 2
            a[i] += coefficient*factor
            b[j] += coefficient*factor
            out[z] = out.get(z,0)+coefficient
            if i in (1,2) and j == 1:
                constant -= 2*coefficient
    assert max(out.values()) <= 24
    assert all(v >= target for v,target in zip(a,target_a))
    assert all(v >= target for v,target in zip(b,target_b))
    assert constant > 0 and constant%4 == 0
    return constant//4


def directional_example():
    # Tall example from the path audit. Rows are closed integer intervals.
    s, d, p, w = 69600,29,3,5
    inv = pow(p,-1,d)

    def a(y):
        if y<=d or y>=s-d:
            return (0,d-1)
        x = (inv*y)%d
        return (x,x)

    ta = 0
    for y in range(s+1):
        lo,hi = a(y)
        ta += hi-lo if y in (0,s) else 2*(hi-lo)+(lo>0)+(hi<d-1)

    tc = 0
    for z in range(s+d+1):
        pieces = []
        for h,l,r in ((0,0,w),(p,1,1+w),(d,0,w)):
            if 0 <= z-h <= s:
                lo,hi = a(z-h)
                pieces.append((lo+l,hi+r))
        pieces.sort()
        last = -1
        size = 0
        for lo,hi in pieces:
            size += max(0,hi-max(last,lo-1))
            last = max(last,hi)
        if z in (0,s+d):
            tc += size-1
            continue
        # The right hull is a sloping edge, a vertical segment, then a sloping edge.
        if z<p:
            right_missing = p*(last-(d-1+w)) < z
        elif z<=s+p:
            right_missing = last < d+w
        else:
            right_missing = (d-p)*(last-(d-1+w)) < s+d-z
        tc += 2*(size-1)+(pieces[0][0]>0)+right_missing
    tb = 4*w+1
    assert (ta,tb,tc) == (137591,21,866004)
    # Twice s times the row-directional surplus.
    assert 2*s*tc-s*(s+2)*tb-2*(s+2)*ta == -335743964
    assert tc-ta-tb > 0 and (tc-ta-tb)**2 >= 4*ta*tb
    return ta,tb,tc


if __name__ == "__main__":
    assert possible_heights() == set(CERTIFICATES)
    print("Lower bounds for six times the directional surplus:",
          [verify(*key,row) for key,row in CERTIFICATES.items()])
    print("Directional example:",directional_example())
