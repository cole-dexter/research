"""Exact replay of the finite cases of the five-point projection lemma."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm


def normalized_height(points, pair):
    (x0, y0), (x1, y1) = pair
    heights = {(x1-x0)*(y-y0) - (y1-y0)*(x-x0) for x,y in points}
    low = min(heights)
    step = gcd(*(h-low for h in heights))
    return tuple(sorted((h-low)//step for h in heights))


def check_finite_cases():
    pairs = set()
    for d in range(1, 5):
        pairs.update(combinations([Fraction(i, d) for i in range(1, d)], 2))
    assert all(lcm(r.denominator, s.denominator) <= 4 for r,s in pairs)
    assert len(pairs) == 4
    assert all(r+s >= Fraction(3,4) for r,s in pairs)
    # Orient each changed coordinate in both ways. For exactly two changes,
    # the two remaining coordinates must be equal, strictly positive, and fixed by the sums.
    ordered = sorted(pairs | {(s,r) for r,s in pairs})
    exceptions = set()
    for (r1,s1),(r2,s2) in product(ordered, repeat=2):
        remainder = 1 - r1 - r2
        if remainder != 1 - s1 - s2 or remainder <= 0:
            continue
        exceptions.add(tuple(sorted(((r1,s1), (r2,s2), (remainder,remainder)))))
    quarter = Fraction(1,4)
    half = Fraction(1,2)
    assert exceptions == {tuple(sorted(((quarter,half), (half,quarter), (quarter,quarter))))}
    print(f'{len(pairs)} unordered small-denominator pairs; one exceptional barycentric orbit')


def check_examples():
    exceptional = [(0,0), (4,0), (0,4), (1,2), (2,1)]
    assert normalized_height(exceptional, [exceptional[0], exceptional[3]]) == (0,5,8,12)
    sharp = [(0,0), (1,0), (2,5), (1,1), (1,2)]
    assert normalized_height(sharp, sharp[:2]) == (0,1,2,5)
    assert max(normalized_height(sharp, uv)[-1] for uv in combinations(sharp, 2)) == 5
    print('Exceptional transversal has diameter 12; the sharp example attains 5')


def check_lattice_triangles(cutoff):
    # Under integer row operations the two independent, ordered triangle vectors
    # can be made (a,0),(b,c) with a,c positive and 0<=b<c.
    counts = Counter()
    for a in range(1, cutoff+1):
        for c in range(1, cutoff//a+1):
            for b in range(c):
                triangle = [(0,0), (a,0), (b,c)]
                interior = [(x,y) for y in range(1,c) for x in range(1,max(a,b)+1)
                            if 0 < c*x-b*y < a*c-a*y]
                for p,q in combinations(interior, 2):
                    points = triangle + [p,q]
                    def qualifies(pair):
                        heights = normalized_height(points, pair)
                        return len(heights) == 4 and heights[-1] >= 5
                    if any(qualifies(uv) for uv in combinations(triangle, 2)):
                        counts['edge'] += 1
                    else:
                        assert any(qualifies(uv) for uv in combinations(points, 2))
                        counts['other'] += 1
    print(f'Triangle determinants up to {cutoff}: {counts["edge"]} edge cases, '
          f'{counts["other"]} nonedge cases')


if __name__ == '__main__':
    check_finite_cases()
    check_examples()
    check_lattice_triangles(24)
