"""Check the one-sided envelope inequality for all real inputs of fixed lengths.

Requires the Python package cvc5 (verified with 1.4.2). The positional arguments
count intervals, so ``2 4`` checks every three-entry and five-entry pair. The
no-argument default is the smallest nontrivial pair, ``2 2``.
"""

import argparse
from itertools import combinations
from time import monotonic

from cvc5.pythonic import And, Distinct, If, Or, Real, RealVal, SolverFor


def disjunction(items):
    return items[0] if len(items) == 1 else Or(*items)


def conjunction(items):
    return items[0] if len(items) == 1 else And(*items)


def visit_count(horizontal_steps, vertical_steps, row, column):
    """Count paths on which the first row and column events share a prefix."""
    total = 0
    for delta in range(1 - horizontal_steps, vertical_steps):
        # Combine all offset pairs whose horizontal minus vertical offset is delta.
        first = max(0, delta)
        last = min(vertical_steps - 1, delta + horizontal_steps - 1)
        multiplicity = last - first + 1
        for tie in (0, 1):
            # Doubled event times use their least significant bit to order ties.
            def horizontal_time(index):
                return 2 * (index * vertical_steps + delta) + tie

            def vertical_time(index):
                return 2 * index * horizontal_steps + 1 - tie

            # No chosen event of one type can follow an unchosen event of the other.
            horizontal_prefix = (
                row == 0
                or column == vertical_steps
                or horizontal_time(row - 1) < vertical_time(column)
            )
            vertical_prefix = (
                column == 0
                or row == horizontal_steps
                or vertical_time(column - 1) < horizontal_time(row)
            )
            if horizontal_prefix and vertical_prefix:
                total += multiplicity
    return total


def profile(name, intervals, first_increment_zero):
    # Independent vertical translations put both starts at zero. A common tilt
    # puts the first increment of the first profile at zero as well.
    heights = [RealVal(0)]
    for index in range(1, intervals + 1):
        if index == 1 and first_increment_zero:
            increment = RealVal(0)
        else:
            increment = Real(f'{name}_step_{index}')
        heights.append(heights[-1] + increment)
    return heights


def above_lower_envelope(heights, index):
    # A supporting lower envelope misses this datum exactly when some chord
    # between a site on the left and a site on the right passes strictly below it.
    below = []
    for left in range(index):
        for right in range(index + 1, len(heights)):
            chord = (right - index) * heights[left] + (index - left) * heights[right]
            below.append((right - left) * heights[index] > chord)
    return disjunction(below)


def rank_at_least(value, others, size):
    # Distinct smaller values are counted once, regardless of their multiplicities.
    witnesses = []
    for group in combinations(others, size):
        conditions = [entry < value for entry in group]
        if size > 1:
            conditions.append(Distinct(*group))
        witnesses.append(conjunction(conditions))
    return disjunction(witnesses)


def scaled_counterexample(solver, r, s):
    a = profile('a', r, first_increment_zero=True)
    b = profile('b', s, first_increment_zero=False)
    rows = []
    minima = []
    for height in range(r + s + 1):
        row = []
        for i in range(max(0, height - s), min(r, height) + 1):
            j = height - i
            row.append((i, j, a[i] + b[j]))
        rows.append(row)
        minimum = Real(f'minimum_{height}')
        solver.add([minimum <= value for _, _, value in row])
        solver.add(disjunction([minimum == value for _, _, value in row]))
        minima.append(minimum)

    def indicator(statement):
        return If(statement, RealVal(1), RealVal(0))

    def misses(heights):
        return sum(indicator(above_lower_envelope(heights, index))
                   for index in range(1, len(heights) - 1))

    # Multiplying Phi by 2rs clears every coefficient denominator.
    total = 2 * r * s * misses(minima)
    total -= 2 * s * (r + s) * misses(a)
    total -= 2 * r * (r + s) * misses(b)
    for row in rows[1:-1]:
        weights = [visit_count(r, s, i, j) for i, j, _ in row]
        if sum(weights) != 2 * r * s:
            raise ArithmeticError('Path mass did not sum to 2rs')
        for index, (_, _, value) in enumerate(row):
            if weights[index] == 0:
                continue
            others = [entry for pos, (_, _, entry) in enumerate(row) if pos != index]
            for threshold in range(1, len(row)):
                total += 2 * weights[index] * indicator(rank_at_least(value, others, threshold))
    return total < 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('intervals', type=int, nargs='*', metavar='N')
    parser.add_argument('--timeout', type=int, default=60,
                        help='solver time limit in seconds (default 60)')
    args = parser.parse_args()
    intervals = args.intervals or [2, 2]
    if len(intervals) != 2 or min(intervals) < 2 or args.timeout < 1:
        parser.error('supply two interval counts of at least two and a positive timeout')
    r, s = intervals
    solver = SolverFor('QF_LRA')
    solver.set('tlimit-per', args.timeout * 1000)
    solver.add(scaled_counterexample(solver, r, s))
    start = monotonic()
    verdict = solver.check()
    print(f'r={r} s={s} result={verdict} solver_seconds={monotonic() - start:.3f}')
    if str(verdict) == 'sat':
        print(solver.model())
    return 0 if str(verdict) == 'unsat' else 1


if __name__ == '__main__':
    raise SystemExit(main())
