"""Exact certificate replay for the three charges (0,1), (1,1), (2,1).

Uses the axial checker's coordinate, symplectic projection and Choi routines.
No tables or numerical optimizers are required. Fourier roots use
omega=(-1+i*sqrt(3))/2. All sums before the final multiplier are integers.
"""
import argparse
import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path

from verify_line_polygon import (
    LABELS, WORDS, WORD_INDEX, TWICE_COSINE, check_disk, choi_ray, dot,
    physical, projected_labels, require,
)

SINE = (0,1,-1)  # 2 sin(2pi*k/3)/sqrt(3)
LOGICAL = tuple(product(range(3), repeat=2))
SITE_COLORS = ((0,1), (1,1), (2,1))


def sector_groups():
    groups = {}
    for label in LABELS:
        sites = physical(label)
        key = tuple(sorted(sites))
        h = tuple((-1)**k * 2**(4-k) for c,d in SITE_COLORS
                  for k in [sum((a+c)%3 == 0 and (b+d)%3 == 0 for a,b in sites)])
        group, expected = groups.setdefault(key, ([],h))
        require(expected == h, 'charge is not constant on the site-permutation orbit')
        group.append(label)
    require(len(groups) == 55, 'wrong number of physical site-permutation orbits')
    return tuple(groups.values())


@lru_cache(None)
def paired_indices(label):
    u,v = label[:3],label[3:]
    pairs = []
    for i,x in enumerate(WORDS):
        y = tuple((a-b)%3 for a,b in zip(u,x))
        k = (dot(v,x)-dot(v,y))%3
        pairs.append((i,WORD_INDEX[y],TWICE_COSINE[k],SINE[k]))
    return pairs


def ppt_value(label, real, imag):
    # This is 54 <b_uv| (|r><r|)^Gamma |b_uv>, with
    # |r> = sum_x (a_x + i sqrt(3) b_x) |x,-x>.
    # For y=u-x take 2 Re[conj(r_x) r_y omega^{v dot (x-y)}].
    return sum((real[x]*real[y] + 3*imag[x]*imag[y])*c
               - 3*(real[x]*imag[y] - imag[x]*real[y])*s
               for x,y,c,s in paired_indices(label))


def fourier_values(frame, syndrome, scale, real, imag):
    require(type(scale) is int and scale > 0 and
            len(real) == len(imag) == 9 and
            all(type(a) is int and type(b) is int and
                a*a + 3*b*b == scale*scale for a,b in zip(real,imag)),
            'invalid complex Fourier unit')
    # The nine unit phases multiply the CONJUGATES of the Fourier amplitudes.
    # For a normalized qutrit separable state, ||F p||_1 <= 3.
    def at(q):
        total = 6*scale
        for j, r, s in zip(LOGICAL,real,imag):
            k = dot(j,q)%3
            total -= r*TWICE_COSINE[k] + 3*s*SINE[k]
        return total
    table = {q:at(q) for q in LOGICAL}
    return {label:table[q] for label,q in projected_labels(tuple(frame),syndrome).items()}


def ray_values(description):
    kind = description[0]
    if isinstance(kind,list):
        return "Choi",choi_ray(description)
    if kind == "ccnr-complex":
        return "CCNR",fourier_values(*description[1:])
    require(kind == "ppt-complex" and len(description) == 3,
            "unknown off-axis ray")
    real, imag = description[1:]
    require(len(real) == len(imag) == 27 and all(type(x) is int for x in real+imag),
            "invalid complex PPT ray")
    return "PPT",{lab:ppt_value(lab,real,imag) for lab in LABELS}


def check_vertex(vertex, groups, cache):
    weight = vertex["weights"]
    require(len(weight) == 3 and all(type(x) is int and x >= 0 for x in weight)
            and sum(weight)>0, "invalid charge weights")
    slack = [Fraction(len(labels)*dot(weight,h)) for labels,h in groups]
    kinds = Counter()
    for multiplier, ray in vertex["rays"]:
        t = Fraction(multiplier)
        require(t > 0, "nonpositive ray coefficient")
        key = json.dumps(ray)
        if key not in cache:
            kind, values = ray_values(ray)
            cache[key] = kind, tuple(sum(values.get(j,0) for j in labels) for labels,_ in groups)
        kind, sums = cache[key]
        kinds[kind] += 1
        for k,v in enumerate(sums):
            slack[k] -= t*v
    require(min(slack)>=0, f"negative orbit-summed residual for {weight}: {min(slack)}")
    print(tuple(weight),dict(kinds),"minimum =", min(slack),"tight =",slack.count(0),"/ 55")
    return tuple(Fraction(x,sum(weight)) for x in weight)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate",type=Path,nargs="?",
                   default=Path(__file__).with_name("off_axis_polygon.json"))
    args = p.parse_args()
    groups, cache = sector_groups(), {}
    vertices = [check_vertex(v,groups,cache) for v in json.loads(args.certificate.read_text())["vertices"]]
    # Physical GL(2,3) matrices [[a,b],[0,1]], a=+-1,b=0,1,2,
    # act on these line charges by x -> ax+b: all six permutations.
    points = {p for v in vertices for p in permutations(v)}
    edges = check_disk(points)
    print(len(vertices),"certified vertices,",len(points),"distinct S3 images,",edges,"hull edges")


if __name__ == "__main__":
    main()
