"""Check the fixed-shift obstruction and the primitive triangle family.

Run with python3 -I fixed_shift_uncrossing.py. All tests use integer arithmetic.
"""


def require(condition, message):
    if not condition:
        raise ValueError(message)


def subtract(p, q):
    return p[0] - q[0], p[1] - q[1]


def turn(p, q, r):
    x, y = subtract(q, p)
    u, v = subtract(r, p)
    return x*v - y*u


def hull(points):
    ordered = sorted(set(points))

    def chain(seq):
        out = []
        for p in seq:
            while len(out) >= 2 and turn(out[-2], out[-1], p) <= 0:
                out.pop()
            out.append(p)
        return out[:-1]

    return chain(ordered) + chain(reversed(ordered))


def sites(poly, strict=False):
    xs, ys = zip(*poly)
    return {(x, y) for x in range(min(xs), max(xs)+1)
            for y in range(min(ys), max(ys)+1)
            if all(turn(poly[i-1], p, (x, y)) >= int(strict)
                   for i, p in enumerate(poly))}


def scale(points, k):
    return [(k*x, k*y) for x, y in points]


def translate(points, p):
    return {(x+p[0], y+p[1]) for x, y in points}


def sumset(a, b):
    return {(x+u, y+v) for x, y in a for u, v in b}


def connected_exterior(a, shifted_b, shifted_sum):
    remaining = a - shifted_b
    if not remaining:
        return True
    todo = [remaining.pop()]
    while todo:
        x, y = todo.pop()
        neighbors = {(u, v) for u, v in remaining if (u+x, v+y) not in shifted_sum}
        remaining -= neighbors
        todo.extend(neighbors)
    return not remaining


def check(n):
    q = [(0, 0), (n, 1), (1, n+1)]
    p = scale(q, 2)
    b = sites(q)
    inside_b = sites(q, strict=True)
    a = set(p) | (sites(p, strict=True) - inside_b)
    out = sumset(a, b)
    t = n*(n+1)-1
    j = len(inside_b)
    require(hull(a) == p and hull(b) == q, "input hulls")
    require(2*j+1 == t and len(b) == j+3 and len(a) == 3*j+3, "Pick counts")
    require(out == sites(scale(q, 3)), "sumset does not fill 3Q")
    require(len(out)+len(sites(scale(q, 3), strict=True))-2 == 9*t,
            "output triangulation count")

    if n > 6:
        return 0, 0
    # P meets x+Q iff x belongs to the polygon P-Q. Outside this finite
    # range strict separation joins all A sites to one maximizing vertex.
    possible = sites(hull(subtract(v, w) for v in p for w in q))
    overlap = {subtract(v, w) for v in a for w in b}
    require(overlap <= possible, "shift range")
    strict = 0
    inside_p = sites(p, strict=True)
    for shift in possible:
        shifted_b = translate(b, shift)
        if shifted_b <= inside_p:
            strict += 1
        require(connected_exterior(a, shifted_b, translate(out, shift)),
                f"disconnected exterior at N={n}, shift={shift}")
    require(strict == j, "number of strictly containing shifts")
    # Nonintegral sample (1/2,-1/2), represented in doubled coordinates.
    a2 = set(scale(a, 2))
    b2 = translate(scale(b, 2), (1, -1))
    sum2 = translate(scale(out, 2), (1, -1))
    require(a2.isdisjoint(b2) and sumset(a2, a2).isdisjoint(sum2), "off-lattice coset")
    return len(possible), len(overlap)


def main():
    totals = [0, 0]
    for n in range(2, 16):
        checked = check(n)
        totals = [a+b for a, b in zip(totals, checked)]
    print("Verified input hulls, Pick counts and complete sums for N=2..15")
    print(f"N=2..6: {totals[0]} lattice shifts with intersecting hulls, "
          f"including {totals[1]} with intersecting supports")


if __name__ == "__main__":
    main()
