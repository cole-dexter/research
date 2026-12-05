"""Verify the exact real-profile rank certificates for N = 5 and N = 6.

From the planar-triangulation project directory:
    python3 -I checks/planar-triangulation/single_arch_rank.py
Only Python's standard library is required.
"""

from itertools import combinations_with_replacement
import json
from math import comb
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer(value):
    return type(value) is int


def comparison(first, second):
    """The linear inequality first >= second, with constant right side zero."""
    return tuple(a - b for a, b in zip(first, second)), 0


def verify_length(n, data):
    # Variables in order: a_1,...,a_(N-1), b_1,...,b_N.
    dim = 2 * n - 1
    zero = (0,) * dim
    basis = [tuple(int(i == j) for j in range(dim)) for i in range(dim)]
    a = [zero, *basis[:n - 1], zero]
    b = [zero, *basis[n - 1:]]
    inputs = [(v, 1) for v in basis[:-1]] + [(basis[-1], 0)]
    # cells[k] records all a_i + b_(k-i), retaining their row index i.
    cells = [{i: tuple(x + y for x, y in zip(a[i], b[k - i]))
              for i in range(max(0, k - n), min(n, k) + 1)}
             for k in range(2 * n)]
    require(len(data) == 2, "missing staircase")
    leaves = splits = 0

    def visit(tree, rows, budget, side):
        nonlocal leaves, splits
        if "dual" in tree:
            coefficients = [0] * dim
            rhs = 0
            for index, scale in tree["dual"]:
                require(integer(index) and 0 <= index < len(rows), "invalid row")
                require(integer(scale) and scale > 0, "invalid multiplier")
                vector, bound = rows[index]
                for j, value in enumerate(vector):
                    coefficients[j] += scale * value
                rhs += scale * bound
            require(not any(coefficients) and rhs > 0, "invalid linear contradiction")
            leaves += 1
            return

        k, indices = tree["chain"]
        require(integer(k) and 1 <= k < 2 * n, "invalid level")
        center = (k + side) // 2
        require(len(indices) == budget[k] + 1, "chain does not exceed budget")
        require(len(set(indices)) == len(indices), "duplicate cell in chain")
        require(all(integer(i) and i in cells[k] and i != center for i in indices),
                "invalid comparison cell")
        chain = [cells[k][i] for i in [*indices, center]]
        children = tree["children"]
        require(len(children) == len(chain) - 1, "missing comparison branch")
        splits += 1
        for first, second, child in zip(chain, chain[1:], children):
            visit(child, rows + [comparison(first, second)], budget, side)

    # A violating rank sum is at most N-2. Reserve one unit at k=N.
    # Every allocation of the remaining N-3 units to 2N-1 levels occurs.
    count = comb(3 * n - 5, n - 3)
    for side, trees in enumerate(data):
        require(len(trees) == count, "missing budget")
        for tree, extras in zip(trees, combinations_with_replacement(range(1, 2 * n), n - 3)):
            budget = [0] * (2 * n)
            for k in (n, *extras):
                budget[k] += 1
            rows = list(inputs)
            for k in range(1, 2 * n):
                if budget[k] == 0:
                    center = (k + side) // 2
                    for i, value in cells[k].items():
                        if i != center:
                            rows.append(comparison(value, cells[k][center]))
            visit(tree, rows, budget, side)
    return 2 * count, leaves, splits


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("single_arch_rank.json").read_text())
    for n in (5, 6):
        budgets, leaves, splits = verify_length(n, data[str(n)])
        print(f"N={n}: both staircases passed; {budgets} budgets, "
              f"{leaves} integer contradictions, {splits} comparison splits.")
