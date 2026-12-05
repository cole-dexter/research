"""Exact actual-set tests of integral-slice equality and its row remainder."""
from fractions import Fraction
from itertools import combinations, product

from check_shared_difference import hull, interiors, output, require


def rows(points):
    levels = sorted({y for _, y in points})
    fibers = [{x for x, z in points if z == y} for y in levels]
    return levels, fibers


def tau(points):
    return len(points) + len(interiors(points)) - 2


def interpolate(profile, theta):
    position = theta * (len(profile)-1)
    index = int(position)
    if index == len(profile)-1:
        return profile[-1]
    weight = position-index
    return (1-weight)*profile[index] + weight*profile[index+1]


def profiles_match(heights, A, B):
    r, s = len(A)-1, len(B)-1
    if heights[-1]-heights[0] != r or any((y-heights[0]) % 1 for y in heights):
        return False, False
    x0 = min(A[0])
    if any(max(row)-min(row) != len(row)-1 or any((x-x0) % 1 for x in row) for row in A):
        return False, False
    cuts = {Fraction(i,r) for i in range(r+1)} | {Fraction(j,s) for j in range(s+1)}
    constant = []
    for extremum in (min, max):
        p, q = [extremum(row) for row in A], [extremum(row) for row in B]
        differences = {interpolate(p,u)-Fraction(r,s)*interpolate(q,u) for u in cuts}
        if len(differences) != 1:
            return False, False
        constant.append(differences.pop())
    return True, constant[0] == constant[1]


def check(A, B):
    heights, a = rows(A)
    _, b = rows(B)
    r, s = len(a)-1, len(b)-1
    C = output(A, B)
    T, t, total = tau(A), tau(B), tau(C)
    surplus = Fraction(total) - (1+Fraction(s,r))*T - (1+Fraction(r,s))*t
    extra = len({y for _, y in C}) - (r+s+1)
    require(surplus >= extra >= 0, 'omitted-level remainder')
    if extra == 0:
        mismatch = 0
        for i in range(1,r+1):
            for j in range(1,s+1):
                length = max(0, min(i*s,j*r)-max((i-1)*s,(j-1)*r))
                left = {x+y for x in a[i] for y in b[j-1]}
                right = {x+y for x in a[i-1] for y in b[j]}
                mismatch += length * len(left ^ right)
        require(2*r*s*surplus >= mismatch, 'symmetric-difference remainder')
    expected_directional, expected_square = profiles_match(heights,a,b)
    mixed = total-T-t
    require((surplus == 0) == expected_directional, 'directional equality')
    require(mixed >= 0 and mixed*mixed >= 4*T*t, 'square-root sign')
    require((mixed*mixed == 4*T*t) == expected_square, 'square-root equality')
    return int(expected_directional), int(expected_square)


def intervals(pairs):
    return {(x,y) for y,(lo,hi) in enumerate(pairs) for x in range(lo,hi+1)}


def main():
    inputs = [intervals(fibers) for fibers in (
        [(0,1),(0,0)], [(0,0),(-1,1),(0,0)], [(0,2),(-2,3),(-2,3),(0,2)],
        [(0,0),(-3,3),(-4,4),(-3,4),(0,2)], [(0,3),(1,4)],
    )]
    grid = list(product(range(3),repeat=2))
    total = directional = square = 0
    for B in inputs:
        samples = [B, output(B, {(0,0),(1,0)}), output(B,B),
                   {(x+Fraction(1,3),y+Fraction(2,3)) for x,y in B},
                   {(0,0),(Fraction(1,2),1),(2,0),(0,3)},
                   {(0,0),(1,0),(1,Fraction(3,2)),(2,3)}]
        for n in range(3,len(grid)+1):
            samples.extend(set(a) for a in combinations(grid,n) if len(hull(a)) >= 3)
        for A in samples:
            d,e = check(A,B)
            total += 1
            directional += d
            square += e
    print(f'{total} actual sums: directional equalities {directional}, square-root equalities {square}')


if __name__ == '__main__':
    main()
