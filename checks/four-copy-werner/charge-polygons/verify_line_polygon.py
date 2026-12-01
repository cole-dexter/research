"""Verify an axial Werner charge polygon using integer and rational arithmetic.

Run python3 verify_line_polygon.py [axial_polygon.json]. Each vertex lists
integer charge weights and positively weighted projected Choi, projected CCNR,
or partial-transpose rays. No optimizer or enumeration database is needed.
"""

import argparse
import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from pathlib import Path

WORDS = tuple(product(range(3), repeat=3))
WORD_INDEX = {word: i for i, word in enumerate(WORDS)}
LABELS = tuple(u + v for u, v in product(WORDS, repeat=2))
AXES = ((0, 1), (1, 0), (1, 1), (1, 2))
TWICE_COSINE = (2, -1, -1)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def symplectic(x, y):
    return (dot(x[:3], y[3:]) - dot(x[3:], y[:3])) % 3


def physical(label):
    u, v = label[:3], label[3:]
    return tuple((a % 3, (b - sum(v)) % 3)
                 for a, b in zip((*u, -sum(u)), (*v, 0)))


def orbit_key(letters):
    # Pointwise stabilizer of the axis (k,0), together with site permutations.
    return min(tuple(sorted(((x+c*y) % 3, (d*y) % 3) for x, y in letters))
               for c in range(3) for d in (1, 2))


def group_labels():
    groups = {}
    for label in LABELS:
        letters = physical(label)
        key = orbit_key(letters)
        eigenvalues = tuple((16, -8, 4, -2, 1)[sum((x+k) % 3 == 0 and y == 0
                                                   for x, y in letters)]
                            for k in range(3))
        if key not in groups:
            groups[key] = ([], eigenvalues)
        members, expected = groups[key]
        require(expected == eigenvalues, 'charge expectation is not orbit-invariant')
        members.append(label)
    require(len(groups) == 18, 'incorrect axial stabilizer')
    return list(groups.values())


@lru_cache(None)
def projected_labels(frame, syndrome):
    """Keep one syndrome of two stabilizers and decode its logical qutrit."""
    require(len(frame) == 4 and all(type(j) is int and 0 <= j < 729 for j in frame),
            'invalid six-trit frame indices')
    require(type(syndrome) is int and 0 <= syndrome < 9, 'invalid syndrome')
    i, j, a, b = (LABELS[k] for k in frame)
    multiples = {tuple(t*x % 3 for x in i) for t in range(3)}
    require(any(i) and j not in multiples and symplectic(i, j) == 0,
            'stabilizers must be independent and commute')
    require(all(symplectic(s, k) == 0 for s in (i,j) for k in (a,b))
            and symplectic(a,b) == 1, 'invalid logical symplectic pair')
    surviving = {}
    for label in LABELS:
        if (symplectic(i,label), symplectic(j,label)) == divmod(syndrome, 3):
            surviving[label] = (symplectic(a,label), symplectic(b,label))
    require(Counter(surviving.values()) == {p: 9 for p in product(range(3), repeat=2)},
            'wrong projected Bell multiplicities')
    return surviving


def choi_ray(description):
    frame, syndrome, axis, shift, center = description
    require(type(axis) is int and 0 <= axis < 4 and shift in (-1,1)
            and type(center) is int and 0 <= center < 9, 'invalid Choi parameters')
    axis_vector = AXES[axis]
    center = divmod(center, 3)
    def value(q):
        difference = dot(axis_vector, q) - dot(axis_vector, center)
        return (2*int(difference % 3 == 0) + int((difference-shift) % 3 == 0)
                -3*int(q == center))
    return {label: value(q) for label, q in projected_labels(tuple(frame), syndrome).items()}


def ccnr_ray(description):
    frame, syndrome, phases, scale = description
    require(type(scale) is int and scale > 0 and len(phases) == 4,
            'invalid filtered CCNR scale or phase count')
    for a, b, d in phases:
        require(all(type(v) is int for v in (a,b,d)) and d > 0 and a*a-a*b+b*b == d*d,
                'invalid unit phase (a+b*omega)/d')
    def value(q):
        result = Fraction(2)
        for axis, (a,b,d) in zip(AXES, phases):
            # The stored phase multiplies omega^(q dot axis), without conjugation.
            k = dot(q,axis) % 3
            result -= Fraction(a*TWICE_COSINE[k]+b*TWICE_COSINE[(k+1)%3], d)
        return scale*result
    table = {q: value(q) for q in product(range(3), repeat=2)}
    return {label: table[q] for label,q in projected_labels(tuple(frame),syndrome).items()}


def ppt_ray(vector):
    require(len(vector) == 27 and all(type(x) is int for x in vector), 'invalid real PPT ray')
    values = {}
    for label in LABELS:
        u, v = label[:3], label[3:]
        value = 0
        for x, rx in zip(WORDS, vector):
            if rx:
                y = tuple((a-b) % 3 for a,b in zip(u,x))
                k = dot(v, x)-dot(v, y)
                value += rx*vector[WORD_INDEX[y]]*TWICE_COSINE[k%3]
        values[label] = value
    return values


def ray_values(description):
    if description[0] == 'ppt':
        return 'PPT', ppt_ray(description[1])
    if description[0] == 'ccnr':
        return 'CCNR', ccnr_ray(description[1])
    require(isinstance(description[0], list), 'unknown certificate ray')
    return 'Choi', choi_ray(description)


def check_vertex(vertex, groups, cache):
    weights = vertex['weights']
    require(len(weights) == 3 and all(type(w) is int for w in weights)
            and sum(weights) > 0, 'invalid vertex weights')
    slacks = [Fraction(len(labels)*dot(weights, h)) for labels,h in groups]
    kinds = Counter()
    for multiplier, description in vertex['rays']:
        multiplier = Fraction(multiplier)
        require(multiplier > 0, 'nonpositive certificate multiplier')
        key = json.dumps(description)
        if key not in cache:
            kind, values = ray_values(description)
            cache[key] = kind, [sum(values.get(s,0) for s in labels) for labels,_ in groups]
        kind, sums = cache[key]
        kinds[kind] += 1
        for i, value in enumerate(sums):
            slacks[i] -= multiplier*value
    require(min(slacks) >= 0, f'negative orbit sum for {weights}: {min(slacks)}')
    print(f'{tuple(weights)}: {sum(kinds.values())} rays; all 18 orbit sums nonnegative')
    return tuple(Fraction(w, sum(weights)) for w in weights), kinds


def turn(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def convex_hull(points):
    def chain(ordered):
        side = []
        for p in ordered:
            while len(side) >= 2 and turn(side[-2],side[-1],p) <= 0:
                side.pop()
            side.append(p)
        return side
    points = sorted(set(points))
    return chain(points)[:-1]+chain(reversed(points))[:-1]


def check_disk(points):
    # Physical inversion k -> -k exchanges the two charged coordinates.
    points = list(points) + [(p[0],p[2],p[1]) for p in points]
    hull = convex_hull([(p[0], p[1]) for p in points])
    require(len(hull) >= 3, 'polygon has no interior')
    center = (Fraction(1,3), Fraction(1,3))
    for a,b in zip(hull, hull[1:]+hull[:1]):
        dx, dy = b[0]-a[0], b[1]-a[1]
        gap = turn(a,b,center)
        # The disk sum(p_i^2) <= 1/2 in the plane sum(p_i)=1 has radius
        # sqrt(1/6). In the first two coordinates its squared support along
        # the normal (-dy,dx) is (dx^2 + dx*dy + dy^2)/9.
        require(gap > 0 and 9*gap*gap >= dx*dx+dx*dy+dy*dy,
                f'polygon edge misses the disk: {a}, {b}')
    return len(hull)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path, nargs='?',
                        default=Path(__file__).with_name('axial_polygon.json'))
    args = parser.parse_args()
    vertices = json.loads(args.certificate.read_text())['vertices']
    groups = group_labels()
    points, cache, counts = [], {}, Counter()
    for vertex in vertices:
        point, kinds = check_vertex(vertex, groups, cache)
        points.append(point)
        counts.update(kinds)
    edges = check_disk(points)
    print(f'{len(points)} certified vertices and their reflections cover the full disk '
          f'({edges} hull edges; {dict(counts)} ray uses).')


if __name__ == '__main__':
    main()
