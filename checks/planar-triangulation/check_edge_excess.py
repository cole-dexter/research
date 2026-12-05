"""Exact finite physical example and Laurent budget consistency checks."""


def require(condition, message):
    if not condition:
        raise ValueError(message)


def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def occupied(poly):
    box = [(x, y)
           for x in range(min(a for a, _ in poly), 1 + max(a for a, _ in poly))
           for y in range(min(b for _, b in poly), 1 + max(b for _, b in poly))]
    def minimum(point):
        return min(orient(poly[j - 1], poly[j], point) for j in range(len(poly)))
    return {q for q in box if minimum(q) >= 0}, {q for q in box if minimum(q) > 0}


def convex_hull(points):
    pts = sorted(points)
    def chain(seq):
        out = []
        for point in seq:
            while len(out) >= 2 and orient(out[-2], out[-1], point) <= 0:
                out.pop()
            out.append(point)
        return out[:-1]
    return chain(pts) + chain(reversed(pts))


def add(first, second):
    return {(x+u, y+v) for x,y in first for u,v in second}


def histories(m, degree, full, inside, expected):
    def validate(history, size, gain):
        require(sum(u for u, _ in history) == size, "wrong layer mass")
        require(sum(c for _, c in history) == gain, "wrong layer gain")
        for z, (u, charge) in enumerate(history):
            cost = min(degree, m - 3 + min(u, m - 2)) if u else 0
            require(charge >= cost, "curve restriction")
            require(sum(c for _,c in history[z+1:]) >= u, "terminal reserve")
            if z + 1 < len(history):
                require(sum(history[z+1]) >= u, "next output dimension")
    validate(full, *expected[0])
    validate(inside, *expected[1])
    for outer, inner in zip(full, inside, strict=True):
        require(inner[0] <= outer[0] and sum(inner) <= sum(outer), "nested dimensions")


def main():
    A, I = occupied([(0,4), (1,0), (7,3)])
    B, H = occupied([(-1,3), (0,0), (5,2), (0,3)])
    C = add(A, B)
    vertices = convex_hull(C)
    Cint = {q for q in C if all(orient(vertices[j-1],vertices[j],q) > 0
                                  for j in range(len(vertices)))}
    outer_shift, inner_shift = add(A, H), add(I, B)
    observed = (len(A), len(I), len(B), len(H), len(C), len(Cint),
                len(outer_shift), len(inner_shift))
    require(observed == (17, 12, 12, 8, 53, 44, 41, 42), "input or sumset")
    require(len(convex_hull(H)) >= 3, "noncollinear inner summand")
    require((outer_shift | inner_shift) == Cint, "exact strict-interior union")
    print("n, i, m, k, |C|, I(C), |A+H|, |I+B| =", observed)
    print("interior-translate union =", len(outer_shift | inner_shift))
    bA, bB, bC = len(A)-len(I), len(B)-len(H), len(C)-len(Cint)
    T, t = len(A)+len(I)-2, len(B)+len(H)-2
    require(bC-bA-bB == 0 and (T,t) == (27,18), "hull excess, triangle counts")
    # Test hypothetical cardinalities, separate from the actual sumsets.
    virtual_size, virtual_inside = 50, 41
    x, y = virtual_size-len(A), virtual_inside-len(I)
    require(x-y == bC-bA and virtual_inside == len(outer_shift), "physical constraints")
    require((x+y-t)**2-4*T*t == -8, "hypothetical sign")
    require((len(C)+len(Cint)-2-T-t)**2-4*T*t == 556, "actual sign")
    histories(len(B), t, [(15,18),(2,13),(0,2)], [(11,18),(1,10),(0,1)],
              [(len(A),x),(len(I),y)])
    histories(len(A), T, [(12,26),(0,12)], [(8,22),(0,11)],
              [(len(B),virtual_size-len(B)),(len(H),virtual_inside-len(H))])
    print("Both orientations admit nested relaxed layer histories. Virtual slack -8, actual slack +556.")


if __name__ == "__main__":
    main()
