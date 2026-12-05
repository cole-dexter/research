"""Exact physical sumsets and polygon checks for the nested row-hole family."""
from itertools import product


def cross(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def hull(points):
    def chain(ordered):
        vertices = []
        for point in ordered:
            while len(vertices) >= 2 and cross(vertices[-2], vertices[-1], point) <= 0:
                vertices.pop()
            vertices.append(point)
        return vertices[:-1]

    ordered = sorted(set(points))
    return chain(ordered) + chain(reversed(ordered))


def edges(vertices):
    return zip(vertices, vertices[1:] + vertices[:1])


def contains(polygon, point, strict=False):
    return all(cross(a,b,point) >= int(strict) for a,b in edges(polygon))


def lattice_sites(polygon):
    xs, ys = zip(*polygon)
    return {(x,y) for x,y in product(range(min(xs), max(xs)+1), range(min(ys), max(ys)+1))
            if contains(polygon,(x,y))}


def sumset(A, B):
    return {(x+u,y+v) for x,y in A for u,v in B}


def area2(polygon):
    return sum(x*v-y*u for (x,y),(u,v) in edges(polygon))


def check(a, length, m, q, w):
    P = [(0,0), (length,0), (length,length+a), (0,a)]
    Q = [(0,0), (q,q*m), (q,q*m+w), (0,w)]
    R = hull(sumset(P,Q))
    occupied = sumset(lattice_sites(P),lattice_sites(Q))
    missing = lattice_sites(R) - occupied
    assert len(missing) == q*sum(max(m-a-w-1-i,0) for i in range(1,length+1))
    assert not any(not contains(R,z,strict=True) for z in missing)
    assert (not missing) == (a+w >= m-2)
    assert area2(R)-area2(P)-area2(Q) == 2*(q*(m*length+a)+w*length)
    return P, Q, R, missing


def check_nested(n):
    length = 20*n+6
    P, Q, R, missing = check(1, length, 8*n, 2, 2*n)
    assert len(missing) == (6*n-2)*(6*n-3)
    assert all(contains(P,(x+18*n+1,y+1),strict=True) for x,y in Q)
    assert all(contains(R,(x,y)) for x,y in product((2,length),(0,18*n)))
    for x,y in product(range(2*n,3*n+1),range(6*n,7*n+1)):
        assert (x,y) in missing
        assert min(x-2,length-x,y,18*n-y) >= 2*n-2


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions.')
    cases = 0
    for a, length, m, q, w in product((1,3), (2,5), (1,4,9), (1,3), (1,2)):
        for scale in (1,2,3):
            check(scale*a,scale*length,m,scale*q,scale*w)
            cases += 1
    for n in (2,3,4,5,8):
        check_nested(n)
    print(f'{cases} exact shape/dilation tests, five strict-containment and depth tests')
