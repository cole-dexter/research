from collections import Counter
from fractions import Fraction
from slope_support import solve_one, shape, height_sets, check_none
stats = Counter()
for heights in height_sets():
    for double in heights:
        h, leaves = solve_one(heights, double)
        for basis in leaves:
            if len(basis) < 3:
                raise ArithmeticError((heights,double,basis))
            p = tuple(-Fraction(e[-1],e[i]) for i,e in enumerate(basis))
            xy = tuple(sorted(zip((0,1,0,*p),h)))
            interior, aligned = shape(xy)
            stats[interior,aligned] += 1
            if interior == 3:
                raise AssertionError((heights, double, p))
assert stats == {(1,3):8,(2,4):3}
print('single normalized solution counts by (interior, largest line):',sorted(stats.items()))
print('no-simple full sweep counts by forced boundary size:',sorted(check_none().items()))
