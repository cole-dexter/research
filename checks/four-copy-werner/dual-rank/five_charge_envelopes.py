"""Verify all three physical five-charge crossing inequalities, exactly.

Run python3 five_charge_envelopes.py from any directory. The partial-transpose
routine and its ternary physical coordinates are shared with charge-polygons.
"""
import json
import sys
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

DIRECTORY = Path(__file__).resolve().parent
sys.path.insert(0, str(DIRECTORY.parent / 'charge-polygons'))
from verify_off_axis import LABELS, physical, ppt_value


def eigenvalue(sites, charge):
    a, b = charge
    return Fraction(-1, 2)**sites.count(((-a) % 3, (-b) % 3))


def group_labels():
    groups = {}
    for label in LABELS:
        orbit = tuple(sorted(physical(label)))
        groups.setdefault(orbit, []).append(label)
    if len(groups) != 55 or sum(map(len, groups.values())) != 729:
        raise ValueError('incorrect site-permutation partition')
    return groups


@lru_cache(None)
def orbit_sums(real, imag):
    if len(real) != 27 or len(imag) != 27 or any(type(a) is not int for a in real + imag):
        raise ValueError('invalid partial-transpose ray')
    return {orbit: sum(ppt_value(label, real, imag) for label in labels)
            for orbit, labels in GROUPS.items()}


def residual_envelope(rays, charges):
    envelope = {orbit: sum(eigenvalue(orbit, charge) for charge in charges)
                for orbit in GROUPS}
    for weight, (kind, real, imag) in rays:
        weight = Fraction(weight)
        if kind != 'ppt-complex' or weight <= 0:
            raise ValueError('expected a positively weighted partial-transpose ray')
        for orbit, total in orbit_sums(tuple(real), tuple(imag)).items():
            envelope[orbit] -= weight * total / len(GROUPS[orbit])
    return envelope


GROUPS = group_labels()


def main():
    data = json.loads((DIRECTORY / 'five_charge_envelopes.json').read_text())
    if [case['center'] for case in data] != [[0,0], [1,0], [1,1]]:
        raise ValueError('the three crossing types are required')
    for case in data:
        a, b = case['center']
        horizontal, vertical = case['rays']
        s = residual_envelope(horizontal, [(j,b) for j in range(3)])
        t = residual_envelope(vertical, [(a,j) for j in range(3)])
        epsilon = Fraction(1, 100)
        for orbit in GROUPS:
            h = eigenvalue(orbit, (a, b))
            left, right = s[orbit]-epsilon, t[orbit]-epsilon
            if left < 0 or right < 0 or left*right < h*h:
                raise ValueError(f'envelope fails at center {(a, b)} on {orbit}')
        print(f'{(a, b)}: {len(horizontal)} + {len(vertical)} PPT rays; '
              'all 55 Hermitian blocks dominate I/100.')
    print('All physical crossings passed rational verification.')


if __name__ == '__main__':
    main()
