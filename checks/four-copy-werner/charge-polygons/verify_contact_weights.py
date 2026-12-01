"""Check product equality weights and Weyl support with exact rational arithmetic.

Run next to the two existing charge-polygon certificates. All ray references
are zero-based [vertex, ray, group-transform, positive multiplier].
"""
from fractions import Fraction
from functools import reduce
from itertools import permutations, product
from math import gcd, lcm
from pathlib import Path
import json

import verify_line_polygon as axial
import verify_off_axis as off_axis

PATH = Path(__file__).resolve().parent
GAP = Fraction(1, 4000)


def normalize(weights):
    return tuple(Fraction(x, sum(weights)) for x in weights)


def primitive(rationals):
    den = lcm(*(x.denominator for x in rationals))
    nums = [int(den*x) for x in rationals]
    common = reduce(gcd, nums)
    return tuple(x//common for x in nums)


def canonical(weights, offset):
    if offset:
        return min(permutations(weights))
    a,b,c = weights
    return min(tuple(weights), (a,c,b))


def tangencies(vertices, offset):
    points = set()
    for v in vertices:
        weight = v['weights']
        for sign, shift in product((1,2), range(3) if offset else (0,)):
            points.add(normalize([weight[(sign*k+shift) % 3] for k in range(3)]))
    hull = [(x,y,1-x-y) for x,y in axial.convex_hull([(a,b) for a,b,c in points])]
    center = (Fraction(1,3),)*3
    contacts = set()
    for a,b in zip(hull, hull[1:] + hull[:1]):
        d = [y-x for x,y in zip(a,b)]
        distance = [c-x for c,x in zip(center,a)]
        scale = axial.dot(distance,d)/axial.dot(d,d)
        projection = [x+scale*y for x,y in zip(a,d)]
        axial.require(0 < scale < 1 and axial.dot(projection, projection) == Fraction(1,2),
                      'edge fails the interior contact test')
        contacts.add(canonical(primitive(projection), offset))
    axial.require(len(hull) == (24 if offset else 22), 'wrong number of tangent edges')
    return contacts


def group_actions(groups, offset):
    ix = {label:i for i,(row,_) in enumerate(groups) for label in row}
    actions = []
    for sign, shift in product((1,2), range(3) if offset else (0,)):
        action = []
        for labels,_ in groups:
            dest = set()
            for label in labels:
                u,v = label[:3],label[3:]
                image = tuple((sign*x+shift*(y-sum(v))) % 3 for x,y in zip(u,v)) + v
                dest.add(ix[image])
            axial.require(len(dest) == 1, 'symmetry splits an orbit')
            action.append(dest.pop())
        axial.require(len(set(action)) == len(groups), 'action must permute the orbits')
        actions.append(action)
    return actions


def physical_support(offset, weight, label):
    if weight == (0,1,1) and offset == 0:
        return label[3:] == (0,0,0)
    if sorted(weight) != [1,1,4]:
        return False
    return any((x+weight.index(4)) % 3 == 0 and (y+offset) % 3 == 0
               for x,y in axial.physical(label))


def attained_profile(offset, weight):
    if weight == (0,1,1):
        labels = [u+(0,0,0) for u in axial.WORDS]
    else:
        shift = int(weight.index(4) != 0)
        labels = [(u,v,shift,0,offset,phase) for u,v,phase in axial.WORDS]
    energies = []
    for charge in range(3):
        hits = [sum((a+charge) % 3 == 0 and (b+offset) % 3 == 0
                    for a,b in axial.physical(z)) for z in labels]
        energies.append(sum(Fraction(-1,2)**n for n in hits)/27)
    axial.require(axial.dot(weight, energies) == 0, 'explicit product misses equality')
    return energies


def check(offset, name, records):
    source = 'off_axis_polygon.json' if offset else 'axial_polygon.json'
    vertices = json.loads((PATH/source).read_text())['vertices']
    groups = off_axis.sector_groups() if offset else axial.group_labels()
    ray_values = off_axis.ray_values if offset else axial.ray_values
    actions = group_actions(groups, offset)
    cache, seen, count = {}, set(), 0
    for entry in records:
        weight = tuple(entry['weights'])
        allowed = set(entry['support'])
        axial.require(tuple(weight) == canonical(weight,offset) and weight not in seen,
                      'repeated or noncanonical contact')
        seen.add(weight)
        axial.require(Fraction(entry['gap']) == GAP, 'wrong stated lower bound')
        energies = [Fraction(axial.dot(weight,h),16*sum(weight)) for _,h in groups]
        for vertex, number, transform, coeff in entry['rays']:
            c = Fraction(coeff)
            axial.require(c > 0, 'nonpositive multiplier')
            if (vertex, number) not in cache:
                ray = vertices[vertex]['rays'][number][1]
                _, values = ray_values(ray)
                cache[vertex,number] = [
                    Fraction(sum(values.get(x,0) for x in labels),len(labels))
                    for labels,_ in groups]
            row = cache[vertex,number]
            energies = [a-c*row[i] for a,i in zip(energies,actions[transform])]
        axial.require(all(e >= (0 if i in allowed else GAP) for i,e in enumerate(energies)),
                      'orbit inequality failed')
        for i,(labels,_) in enumerate(groups):
            axial.require(all((i in allowed) == physical_support(offset,weight,w) for w in labels),
                          'support does not match the physical identity criterion')
        if allowed:
            energies = attained_profile(offset,weight)
            print(name, weight, 'achieved charge profile', *map(str,energies))
        else:
            count += 1
    axial.require(seen == tangencies(vertices,offset), 'contact list is incomplete')
    print(name, count, 'representatives have product energy at least', GAP)


def main():
    data = json.loads((PATH/'contact_weights.json').read_text())
    check(0,'axial',data['axial'])
    check(1,'off-axis',data['off-axis'])


if __name__ == '__main__':
    main()
