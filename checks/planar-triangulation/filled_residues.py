"""Physical sumsets for full nonzero degree-one residue classes."""
from itertools import product


def polygon(h,a,b,size):
    area = h*b
    sites = {}
    for x in range(size*min(0,a), size*max(h,a)+1):
        for y in range(size*b+1):
            coords = (size*area-b*x+(a-h)*y, b*x-a*y, h*y)
            if min(coords)>=0:
                alpha = tuple(c%area for c in coords)
                sites[x,y] = (sum(alpha)//area,min(coords)>0)
    return sites


def deficit(sites,occupied):
    return sum(1+int(strict) for p,(_,strict) in sites.items() if p not in occupied)


def add(points,small):
    return {(x+u,y+v) for x,y in points for u,v in small}


def verify(h,a,b,size,exhaust):
    base = polygon(h,a,b,1)
    stages = [polygon(h,a,b,size+k) for k in range(3)]
    must = {(0,0),(size*h,0),(size*a,size*b)}
    must |= {p for p,(grade,_) in stages[0].items() if grade==1}
    optional = sorted(set(stages[0])-must)
    families = [set()]
    if exhaust and len(optional)<=10:
        families = [{p for p,v in zip(optional,bits) if v}
                    for bits in product((False,True),repeat=len(optional))]
    else:
        families += [set(optional), set(optional[::2]), set(optional[1::4])]
    stats = []
    for extra in families:
        occupied = must | extra
        defects = [deficit(stages[0],occupied)]
        strict_counts = []
        for k in (1,2):
            occupied = add(occupied,base)
            holes = set(stages[k])-occupied
            assert all(stages[k][p][0]==0 for p in holes)
            strict = {p for p in holes if stages[k][p][1]}
            assert k<2 or not strict
            if any(g==1 and not inside for g,inside in base.values()):
                assert not strict
            defects.append(deficit(stages[k],occupied))
            strict_counts.append(len(strict))
            assert defects[-1]<=defects[-2]
        stats.append((defects,strict_counts))
    return stats


def main():
    tests = 0
    for args in ((1,1,2),(1,2,3),(2,1,3),(2,3,2),(1,3,7),(3,2,3)):
        for size in range(1,5):
            tests += len(verify(*args,size,True))
    print(f"Verified {tests} small physical supports through two steps.")
    deficits, holes = verify(1,4,101,7,False)[0]
    assert deficits == [2148,57,12] and holes == [21,0]
    print(f"Area 101 example: weighted deficits {deficits}, strict holes {holes}.")


if __name__ == "__main__":
    main()
