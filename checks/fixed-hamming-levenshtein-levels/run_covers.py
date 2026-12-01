#!/usr/bin/env python3
"""Check the bipartite-cover expression for fixed run patterns, using integer arithmetic."""
import argparse
from functools import cache
from itertools import combinations, groupby, product
from math import prod


def canonical_runs(word):
    names, pattern, lengths = {}, [], []
    for letter, group in groupby(word):
        pattern.append(names.setdefault(letter, len(names)))
        lengths.append(sum(1 for _ in group))
    return tuple(pattern), tuple(lengths)


def gap_from_positions(word):
    """Maximum weighted increasing matching, minus the word length."""
    previous = [0] * (len(word) + 1)
    for left in word:
        current = [0]
        for j, right in enumerate(word):
            current.append(max(previous[j+1], current[j],
                               previous[j] + 1 + (left != right)))
        previous = current
    return previous[-1] - len(word)


def staircases(r):
    for vertical in combinations(range(2*(r-1)), r-1):
        vertical = set(vertical)
        i = j = 0
        cells = [(i, j)]
        for step in range(2*(r-1)):
            if step in vertical:
                i += 1
            else:
                j += 1
            cells.append((i, j))
        yield cells


@cache
def linear_forms(pattern):
    """One family for each path. Each family is minimized, then paths are maximized."""
    r = len(pattern)
    families = set()
    for cells in staircases(r):
        forms = set()
        for left in product(range(3), repeat=r):
            right = [0] * r
            for i, j in cells:
                weight = 1 + (pattern[i] != pattern[j])
                right[j] = max(right[j], weight-left[i])
            forms.add(tuple(x+y-1 for x,y in zip(left, right)))
        # Lengths are nonnegative, so remove componentwise-dominated affine forms.
        small = []
        for form in sorted(forms, key=lambda a: (sum(a), a)):
            if not any(all(x <= y for x,y in zip(other, form)) for other in small):
                small.append(form)
        families.add(tuple(sorted(small)))
    return tuple(sorted(families))


def gap_from_runs(pattern, lengths):
    return max(min(sum(a*b for a,b in zip(f, lengths)) for f in family)
               for family in linear_forms(pattern))


def skel(r, used=(), highest=-1):
    if len(used) == r:
        yield used
    else:
        for letter in range(highest+2):
            if not used or used[-1] != letter:
                yield from skel(r, used+(letter,), max(highest, letter))


def compositions(n, r):
    if r == 1:
        if n >= 1:
            yield (n,)
    else:
        for a in range(1, n-r+2):
            for tail in compositions(n-a, r-1):
                yield (a,)+tail


def count_gap(n, s, level):
    """Finite run-pattern count at a specified n; also used to calculate numerator coefficients."""
    total = 0
    for r in range(3, min(n, level+2)+1):
        for pattern in skel(r):
            colors = max(pattern)+1
            if colors > s:
                continue
            weight = prod(s-j for j in range(colors))
            total += weight*sum(gap_from_runs(pattern,d)==level for d in compositions(n,r))
    return total


def exact_levels(n,s):
    totals = [0]*(n+1)
    for word in product(range(s), repeat=n):
        totals[gap_from_positions(word)] += 1
    return totals


def verify():
    # Compressed optimization and also its homogeneity on every canonical skeleton up to four runs.
    checked = 0
    for r in range(1,5):
        for pattern in skel(r):
            for d in product(range(1,4), repeat=r):
                word = tuple(c for c,size in zip(pattern,d) for _ in range(size))
                g = gap_from_positions(word)
                if gap_from_runs(pattern,d) != g:
                    raise AssertionError((pattern,d,g))
                if gap_from_positions(tuple(c for c in word for _ in range(2))) != 2*g:
                    raise AssertionError(('dilation',word,g))
                checked += 1
    print(f"compressed integer covers and doubled words: {checked} profiles")
    for s,nmax in [(2,10),(3,8)]:
        for n in range(3,nmax+1):
            levels = exact_levels(n,s)
            for i in [1,2]:
                if count_gap(n,s,i) != levels[i]:
                    raise AssertionError((n,s,i))
            if n==nmax:
                print(f"alphabet {s}, lengths 3..{nmax}, gap 1 and 2 counts agree; "
                      f"last counts {levels[1]}, {levels[2]}")
    for i in range(1,10):
        h = i//2
        n = 3*i+7
        singles = h+i%2
        for d in compositions(n-singles,h+2):
            last_zero = len(d) if i%2 else len(d)-1
            word = '1'.join('0'*m for m in d[:last_zero])
            if i%2==0:
                word += '1'*d[-1]
            if gap_from_positions(word)!=i:
                raise AssertionError(('lower family',i,d))
            # The finite tests deliberately sample this last construction, which has
            # binomially many words as n increases.
            if d[0]==2:
                break
    print("binary sharp-degree witnesses: verified sampled compositions for gaps 1..9")


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--count', type=int, nargs=3, metavar=('LENGTH','ALPHABET','GAP'))
    args = parser.parse_args()
    if args.count:
        n,s,i=args.count
        if n<3 or s<2 or i<1:
            parser.error('require length >= 3, alphabet >= 2 and gap >= 1')
        print(count_gap(n,s,i))
    else:
        verify()
