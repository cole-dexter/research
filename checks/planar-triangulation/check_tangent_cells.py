"""Exact tangent-cell areas for saturated parallelogram transfers."""
from fractions import Fraction as F
from itertools import combinations, product


def minus(a, b):
    return a[0] - b[0], a[1] - b[1]


def det(a, b):
    return a[0]*b[1] - a[1]*b[0]


def hull(points):
    def chain(ordered):
        vertices = []
        for p in ordered:
            while len(vertices) >= 2 and det(minus(vertices[-1], vertices[-2]),
                                              minus(p, vertices[-1])) <= 0:
                vertices.pop()
            vertices.append(p)
        return vertices[:-1]

    ordered = sorted(points)
    return chain(ordered) + chain(reversed(ordered))


def edges(vertices):
    return zip(vertices, vertices[1:] + vertices[:1])


def clip(poly, direction):
    """Keep det(direction,x) >= 0. Intersections use rational interpolation."""
    result = []
    for p, q in edges(poly):
        a, b = det(direction, p), det(direction, q)
        if a >= 0:
            result.append(p)
        if a*b < 0:
            s = F(a, a-b)
            result.append(tuple(x + s*(y-x) for x, y in zip(p, q)))
    return result


def masses(points, denominator, residues):
    vertices = hull(points)
    assert len(vertices) >= 3
    cell = [(-1,-1), (1,-1), (1,1), (-1,1)]
    weights = dict.fromkeys(residues, 0)
    interiors = 0
    for p in points:
        directions = [minus(y, x) for x, y in edges(vertices)
                      if det(minus(y, x), minus(p, x)) == 0]
        polygon = cell
        for v in directions:
            polygon = clip(polygon, v)
        # Twice the unit-scaled clipping square's area is eight.
        value = F(sum(det(x, y) for x, y in edges(polygon)), 8)
        assert 0 < value <= 1
        interiors += not directions
        weights[tuple(i % denominator for i in p)] += value
    assert 2*sum(weights.values()) == len(points) + interiors - 2
    return tuple(weights.values())


def add(A, B):
    return {(x+u, y+v) for x, y in A for u, v in B}


def verify_transfers(a, w):
    assert min(w) >= max(a)
    for mass, output in zip(a, w):
        excess = output-mass-1
        assert excess >= 0 and excess**2 >= 4*mass


def hexagon(h):
    square = set(product(range(0, 3*h+1, 3), repeat=2))
    negative = {(x-1, y-1) for x, y in square}
    positive = set(product(range(1, 3*h, 3), repeat=2))
    return square | negative | positive


def check_examples():
    residues = [(0,0), (1,1), (2,2)]
    B = set(product((0,3), repeat=2)) | {(1,1), (2,2)}
    assert masses(B, 3, residues) == (1,1,1)
    for h in range(1, 21):
        A = hexagon(h)
        C = add(A, B)
        assert C == hexagon(h+1)
        a = masses(A, 3, residues)
        w = masses(C, 3, residues)
        assert a == (h*(h+1), h*h, h*(h+1))
        assert w == ((h+1)*(h+2), (h+1)**2, (h+1)*(h+2))
        verify_transfers(a, w)
        G = max(a)
        assert G*(w[1]-a[1]-1)**2 - (G+a[1])**2 == -h**2
        assert (sum(w)-sum(a)-3)**2 - 12*sum(a) == 4
        # This second pair of arrays is algebraic, with no claimed point realization.
        a = (h*h, (h+1)**2)
        w = ((h+1)**2, (h+2)**2)
        verify_transfers(a,w)
        assert (sum(w)-sum(a)-2)**2 - 8*sum(a) == -4


def small_regressions():
    tested = 0
    for residues in ([(0,0), (1,1)], [(0,0), (1,0)]):
        B = {(x,y) for x,y in product(range(3), repeat=2) if (x%2,y%2) in residues}
        potential = sorted((x,y) for x,y in product(range(4), repeat=2)
                           if (x%2,y%2) in residues)
        for size in range(3, len(potential)+1):
            for A in combinations(potential, size):
                if len(hull(A)) >= 3:
                    verify_transfers(masses(A,2,residues), masses(add(A,B),2,residues))
                    tested += 1
    return tested


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    check_examples()
    print("Exact hexagon and scalar examples for heights 1–20")
    print(f"{small_regressions()} further physical transfer checks, including empty classes")
