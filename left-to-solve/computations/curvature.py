"""Numerical checks of the length bounds and limiting examples in curvature-disk.md.
Run with Python 3. These finite tests complement the geometric proof.
"""
from cmath import exp, phase
from math import cos, pi, sin, tan
from random import Random


def bounds(z):
    edges = [b - a for a, b in zip(z, z[1:] + z[:1])]
    turns = [phase(b/a) for a, b in zip(edges, edges[1:] + edges[:1])]
    length = sum(map(abs, edges))
    m = round(sum(turns) / (2*pi))
    q = sum(map(abs, turns))/2 - pi
    if m == 0:
        assert length <= 4 + 2*q + 1.e-10
    if abs(m) == 1 and q <= pi:
        upper = 2*pi + 2*tan(q/2) - q if q <= 2*pi/3 else 2*q + 4*sin(q/2)
        assert length <= upper + 1.e-10
    return length, m, q


def arc(a, b, steps):
    return [exp(1j * (a + (b-a)*i/steps)) for i in range(steps+1)]


def main():
    rng = Random(361933)
    tested = [0, 0]
    for j in range(50000):
        n = rng.randint(3, 10)
        angles = [rng.uniform(0, 2*pi) for _ in range(n)]
        if j % 2:
            angles.sort()
        z = [exp(a*1j) * (1 if j % 3 == 0 else rng.random()) for a in angles]
        length, m, q = bounds(z)
        if m == 0 or (abs(m) == 1 and q <= pi):
            tested[abs(m)] += 1
    print('Random polygon checks for indices 0 and ±1', tested)

    for j in range(1, 40):
        q = j*pi/40
        a = q/2
        right = arc(-a, a, 1000)
        left = [-z for z in reversed(right)]
        length, m, observed = bounds(right + left)
        assert m == 0 and abs(length - (4+2*q)) < 1.e-5 and abs(q-observed) < 0.004
        if q < 2*pi/3:
            apex = cos(a) - sin(a)*tan(a)
            target = 2*pi + 2*tan(a) - q
        else:
            # Index-one version when the corner reaches the opposite boundary.
            a, apex = pi - q, -1
            target = 2*q + 4*sin(q/2)
        length, m, observed = bounds(arc(a, 2*pi-a, 1000) + [apex])
        assert m == 1 and abs(length-target) < 2.e-5 and abs(q-observed) < 0.004
    print('All limiting constructions agree.')


if __name__ == '__main__':
    main()
