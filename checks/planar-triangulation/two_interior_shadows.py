"""Exact small-parameter Gardner–Gronchi shadows for two-interior rank-three summands."""
from itertools import count


def long_simplex_segment(m, length):
    step = m - 3
    points = []
    for weight in count():
        for x in range(weight % step, weight + 1, step)[::-1]:
            yz = (weight - x) // step
            for y in range(yz, -1, -1):
                points.append((x, y, yz-y))
                if len(points) == length:
                    return points


def verify():
    cases = 0
    violations = []
    for m in range(5, 12):
        points = long_simplex_segment(m, 4*m)
        fixed = points[:m]
        expected = [(a, 0, 0) for a in range(m-2)] + [(0, 1, 0), (0, 0, 1)]
        if fixed != expected:
            raise ArithmeticError(('fixed summand', m))
        sums = set()
        for q, (x,y,z) in enumerate(points, 1):
            sums.update((x+a, y+b, z+c) for a,b,c in fixed)
            g = len(sums)-q
            deficit = 2*m*(q-1)-g*(g-m)
            if deficit > m-1:
                raise ArithmeticError(('excess deficit',m,q,g,deficit))
            if q >= m-2 and deficit > 0:
                violations.append((m,q,g,deficit))
            cases += 1
    if violations != [(5,5,9,4)]:
        raise ArithmeticError(('exceptional list', violations))
    print(f'{cases} exact shadows passed for 5 <= m <= 11 and 1 <= q <= 4m')
    print('Exceptions to zero deficit at q >= m-2:', violations)


if __name__ == '__main__':
    verify()
