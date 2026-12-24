"""Exact finite search for a violation of Meng's projective cube bound.

Run python3 verify.py 100. No dependencies. Tests dimensions 5 <= d <= N,
d dividing N. Use --all to also test dimensions not dividing N.
Bit i represents residue i. A candidate complement B must contain 0
(otherwise use d zero generators), and d*|B| < N.
"""
import argparse
from math import gcd


def counterexample(n, d):
    limit = (n - 1) // d
    if limit < 1:
        return None
    # If 1,...,d-1 times x all lie outside B, then fewer than N choices
    # of y are forbidden by the d tests y+jx in B. This supplies a cube.
    # Thus B hits every edge below. Edges containing zero are already hit.
    if all(gcd(j, n) == 1 for j in range(1, d)):
        # Each multiplier is a permutation, covering at most |B| choices.
        return None
    edges = {sum(1 << y for y in {x*j % n for j in range(1, d)})
             for x in range(1, n)}
    edges = sorted((e for e in edges if not e & 1), key=int.bit_count)
    full = (1 << n) - 1

    def cube(blocked, sums, depth, lo):
        # sums includes the empty sum. Test the *new* nonempty sums,
        # including any that wrap to zero, before merging the two sets.
        if depth == d:
            return sums ^ 1
        for i in range(lo, n):
            shifted = ((sums << i) & full) | (sums >> (n - i))
            if not shifted & blocked:
                result = cube(blocked, sums | shifted, depth + 1, i)
                if result:
                    return result
        return 0

    def visit(blocked, remaining, forbidden):
        budget = limit - blocked.bit_count()
        if not remaining:
            # Any cube here must be hit by every successful extension.
            # Sorted generators cover all multisets including repetitions.
            witness = cube(blocked, 1, 0, 1)
            if not witness:
                return blocked
            remaining = [witness]
        if not budget:
            return None
        # Pairwise disjoint requirements need distinct new elements.
        used = 0
        for edge in remaining:
            if not edge & used:
                used |= edge
                budget -= 1
                if budget < 0:
                    return None
        choices = remaining[0] & ~forbidden
        while choices:
            bit = choices & -choices
            choices -= bit
            result = visit(blocked | bit, [e for e in remaining if not e & bit], forbidden)
            if result is not None:
                return result
            forbidden |= bit  # earlier branches already cover sets with this bit
        return None

    return visit(1, edges, 0)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('maximum', type=int)
    parser.add_argument('--all', action='store_true')
    args = parser.parse_args()
    count = 0
    for n in range(5, args.maximum + 1):
        for d in range(5, n + 1):
            if n % d and not args.all:
                continue
            b = counterexample(n, d)
            if b is not None:
                raise SystemExit(f'Check N={n}, d={d}, B={[i for i in range(n) if b >> i & 1]}')
            count += 1
        print(f'Checked through N={n}, {count} pairs, no violation', flush=True)
