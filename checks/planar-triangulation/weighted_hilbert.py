"""Replay the weighted hole threshold and the triangular obstruction examples."""
from math import comb, gcd, isqrt


def macaulay_raise(value, degree):
    """Greedy binomial expansion followed by the Macaulay degree shift."""
    raised = 0
    for index in range(degree, 0, -1):
        if value == 0:
            break
        low, high = index, index + value + 1
        while high - low > 1:
            mid = (low + high) // 2
            if comb(mid, index) <= value:
                low = mid
            else:
                high = mid
        raised += comb(low + 1, index + 1)
        value -= comb(low, index)
    assert value == 0
    return raised


def cross(origin, first, second):
    return ((first[0] - origin[0]) * (second[1] - origin[1])
            - (first[1] - origin[1]) * (second[0] - origin[0]))


def scaled(point, scale):
    return (scale * point[0], scale * point[1])


def triangle_sites(vertices):
    assert cross(*vertices) > 0
    xs, ys = zip(*vertices)
    return {(x, y) for x in range(min(xs), max(xs) + 1)
            for y in range(min(ys), max(ys) + 1)
            if all(cross(vertices[i - 1], vertices[i], (x, y)) >= 0 for i in range(3))}


def sumset(first, second):
    return {(x + u, y + v) for x, y in first for u, v in second}


def triangles(points, vertices):
    assert all(v in points for v in vertices)
    interior = sum(all(cross(vertices[i - 1], vertices[i], p) > 0 for i in range(3))
                   for p in points)
    return len(points) + interior - 2


def check_thresholds():
    for scale in range(4, 50):
        r = min(scale, (3 + isqrt(9 + 8 * scale)) // 2)
        cutoff = (r + 1) * (scale + 1) - (r + 1) * r // 2 - 1
        for holes in range(1, cutoff + 1):
            assert scale * (macaulay_raise(holes, scale) - holes - 1) <= holes


def check_numerical_limit():
    q = [(0, 0), (1, 0), (2, 9)]
    b = triangle_sites(q)
    p = [scaled(v, 4) for v in q]
    holes = {(1, 0), (1, 1), (2, 1), (1, 2), (2, 2), (1, 3), (2, 3), (1, 4)}
    full = triangle_sites(p)
    assert holes <= full
    differences = {(x - u, y - v) for x, y in b for u, v in b}
    seen = {min(holes)}
    while True:
        reached = holes.intersection(sumset(seen, differences))
        if seen == reached:
            break
        seen = reached
    assert seen == holes
    a = full - holes
    assert triangles(a, p) == 129 and 4 * 4 * 9 - 129 == 15
    output = sumset(a, b)
    output_tau = triangles(output, [scaled(v, 5) for v in q])
    assert 225 - output_tau == 6
    assert macaulay_raise(15, 4) - 1 == 20
    # The required integer output deficit is at most 18.
    assert (225 - 18 - 129 - 9) ** 2 >= 4 * 9 * 129 > (225 - 19 - 129 - 9) ** 2


def check_triangular_families():
    for q in [[(0, 0), (1, 0), (2, 9)], [(0, 0), (2, 0), (1, 4)],
              [(0, 0), (3, 0), (1, 6)]]:
        b = triangle_sites(q)
        area2 = cross(*q)
        base_length = q[1][0]
        boundary = sum(gcd(abs(q[i][0] - q[i - 1][0]), abs(q[i][1] - q[i - 1][1]))
                       for i in range(3))
        for core_scale in [1, 2, 3, 6, 9]:
            distance = core_scale + 3
            scale = core_scale + distance
            p = [scaled(v, scale) for v in q]
            output_hull = [scaled(v, scale + 1) for v in q]
            core = triangle_sites([scaled(v, core_scale) for v in q])
            a = sumset(core, {scaled(q[2], distance)}) | set(p[:2])
            input_tau = triangles(a, p)
            output_tau = triangles(sumset(a, b), output_hull)
            assert input_tau == area2 * core_scale ** 2 + core_scale * base_length + 1
            assert output_tau == (area2 * (core_scale ** 2 + 2 * core_scale + 3)
                                  + core_scale * base_length + boundary + 1)
            surplus = output_tau - input_tau - area2
            assert surplus >= 0 and surplus ** 2 >= 4 * area2 * input_tau
            holes = scale ** 2 * area2 - input_tau
            new_holes = (scale + 1) ** 2 * area2 - output_tau
            assert new_holes - holes == 2 * area2 * (distance - 1) - boundary
            if core_scale >= 6:
                assert scale * (new_holes - holes) > holes


if __name__ == '__main__':
    check_thresholds()
    check_numerical_limit()
    check_triangular_families()
    print('Degree thresholds k=4..49, the weighted-deficit-15 example, and 15 triangle pairs passed.')
