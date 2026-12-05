"""Exact rank, coupling and physical sumset checks for the interval 1 < l/k < 2."""
from itertools import product
from random import Random

from coarse_triangle_samples import check_matching, loss, require, residues, sites, sums


def extend_ranks(old, capacity):
    total = [0] * (len(old) + capacity)
    for index, count in enumerate(old):
        for added in range(capacity + 1):
            total[index + added] += count
    return total


def ranks(capacities):
    old = [1]
    for capacity in capacities:
        old = extend_ranks(old, capacity)
    return old


def verify_adjacent_couplings():
    count = 0
    for first, second, last in product(range(7), repeat=3):
        old = ranks((first, second))
        total = extend_ranks(old, last)
        for h in range(len(total) - 1):
            current = following = 0
            for i, mass in enumerate(old):
                previous = current
                if 0 <= h - i <= last:
                    current += mass
                if 0 <= h + 1 - i <= last:
                    following += mass
                require(previous * total[h+1] <= following * total[h] <= current * total[h+1],
                        (first, second, last, h, i))
            count += 1
    return count


def verify_ranks():
    templates = [(0, 0), (1, 0), (2, 0), (0, 3), (1, 1)]
    scales = 0
    for l in range(3, 81):
        profiles = {}
        for p, z in templates:
            profiles[p, z] = ranks([l-2] * z + [l-1] * (3-z))
        for k in range(l//2 + 1, l):
            delta = 2*k-l
            expected = [l*(delta+9)-4, l*(delta+3), l*(delta-3),
                        l*(delta-3)+2, l*(delta-1)]
            new = []
            old = []
            for (p, z), value in zip(templates, expected):
                t = l-p-z
                profile = profiles[p, z]
                old.append(profile[t])
                new.append(profile[t+k])
                require(2*((l+k)*old[-1] - l*new[-1]) == k*value, (p, z, l, k))
            require(l*(new[1]+new[2]) <= (l+k)*(old[1]+old[2]), 'matched residues')
            if l >= 4:
                require(l*(new[0]*old[3]+new[3]*old[0]) <= 2*(l+k)*old[0]*old[3],
                        'zero class, whole plus interior')
            scales += 1
    return scales


def verify_triangles():
    rng = Random(30911)
    tested = physical_holes = 0
    shapes = [((1, 0), (0, 1)), ((2, 0), (0, 1)), ((2, 1), (1, 2)),
              ((3, 0), (1, 2)), ((2, 1), (1, 5))]
    for u, v in shapes:
        d, group = residues(u, v)
        check_matching(d, group)
        for k, l in [(2, 3), (3, 4), (3, 5), (4, 6), (4, 7), (5, 8)]:
            a = sites(k, d, group)
            full = sites(l, d, group)
            hull_sum = sites(l+k, d, group)
            vertices = {x for x in full if x.count(0) == 2}
            extra = sorted(full - vertices)
            if len(extra) <= 8:
                supports = ({x for x, take in zip(extra, mask) if take}
                            for mask in product((False, True), repeat=len(extra)))
            else:
                supports = (set(), set(extra), {x for x in extra if min(x) == 0},
                            {x for x in extra if min(x) > 0},
                            {x for x in extra if sum(q % d for q in x) == d},
                            {x for x in extra if sum(q % d for q in x) == 2*d},
                            *({x for x in extra if rng.randrange(30) < threshold}
                              for threshold in (1, 3, 12, 23)))
            for extra_sites in supports:
                b = vertices | extra_sites
                c = sums(a, b)
                db, dc = loss(full, b), loss(hull_sum, c)
                require(l*dc <= (l+k)*db, (u, v, k, l, db, dc))
                physical_holes += dc > 0
                tested += 1
    require(physical_holes > 0, 'expected actual incomplete sums')
    return tested, physical_holes


def polygon_sites(polygon, h):
    scaled = [(h*x, h*y) for x, y in polygon]
    sites_with_weight = {}
    for x in range(min(v[0] for v in scaled), max(v[0] for v in scaled)+1):
        for y in range(min(v[1] for v in scaled), max(v[1] for v in scaled)+1):
            sides = [(b[0]-a[0])*(y-a[1]) - (b[1]-a[1])*(x-a[0])
                     for a, b in zip(scaled, scaled[1:] + scaled[:1])]
            if min(sides) >= 0:
                sites_with_weight[x, y] = 1 if min(sides) == 0 else 2
    return sites_with_weight


def verify_polygon():
    polygon = [(0, 0), (2, 0), (3, 4), (0, 3)]
    k, l = 3, 5
    a, full, hull = [polygon_sites(polygon, h) for h in (k, l, k+l)]
    b = {(l*x, l*y) for x, y in polygon}
    b.update((x, y) for (x, y), weight in full.items() if weight == 2 and (x+2*y) % 11 == 1)
    c = {(x+u, y+v) for x, y in a for u, v in b}
    db = sum(full[z] for z in full.keys() - b)
    dc = sum(hull[z] for z in hull.keys() - c)
    require(0 < l*dc <= (l+k)*db, 'polygon with omitted boundary and interior sites')
    return len(a), len(b), len(c), db, dc


if __name__ == '__main__':
    print('Adjacent rank couplings:', verify_adjacent_couplings())
    print('Five exact rank formulas at scale pairs:', verify_ranks())
    print('Actual triangle supports, including incomplete sums:', verify_triangles())
    print('Quadrilateral |A|, |B|, |A+B|, input/output deficits:', verify_polygon())
