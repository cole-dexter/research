#!/usr/bin/env python3
"""Check the finite claims about Meng's Conjectures 4 and 10 with exact integers.

Run with Python 3.8+ and its standard library. For a candidate complement B,
the diagonal condition requires B to meet {x, 2x, ..., (d-1)x} for every
relevant generator x. We test both definitions of "relevant", all x and x != 0.
Since d divides N, a counterexample must have |B| <= N/d - 1.

An exhaustive branching search starts from an empty B, chooses an unmet edge
and tries each of its members. Every feasible complement extends some leaf.
Branches with no remaining budget cannot meet another edge. Supersets of a
reported leaf also meet every edge. For the four exceptions used below, all
leaves exhaust the budget, so these are precisely the four eligible complements.
"""

from itertools import combinations_with_replacement


def check(condition, message):
    if not condition:
        raise ValueError(message)


def diagonal_edges(n, d, include_zero):
    first = 0 if include_zero else 1
    edges = {frozenset(k * x % n for k in range(1, d)) for x in range(first, n)}
    return sorted(edges, key=lambda e: (len(e), sorted(e)))


def hitting_sets(edges, budget):
    """Return leaf sets meeting all hyperedges within the stated cardinality."""
    leaves = set()
    visited = set()

    def visit(chosen, unhit):
        if chosen in visited:
            return
        visited.add(chosen)
        if not unhit:
            leaves.add(chosen)
        elif len(chosen) < budget:
            for x in sorted(unhit[0]):
                visit(chosen | {x}, [e for e in unhit if x not in e])

    visit(frozenset(), edges)
    return leaves


def subset_sums(n, generators):
    """Distinct nonempty indexed subset sums, allowing repeated generators."""
    sums = set()
    for g in generators:
        sums |= {g % n} | {(s + g) % n for s in sums}
    return sums


def verify_minimum():
    survivors = {}
    for include_zero in (True, False):
        convention = "all x" if include_zero else "nonzero x"
        smaller_pairs = 0
        at_40 = {}
        for n in range(1, 41):
            for d in range(2, n + 1):
                if n % d:
                    continue
                hits = hitting_sets(diagonal_edges(n, d, include_zero), n // d - 1)
                if n < 40:
                    check(not hits, (convention, n, d, hits))
                    smaller_pairs += 1
                elif hits:
                    at_40[d] = hits
        check(smaller_pairs == 111, (convention, smaller_pairs))
        check(set(at_40) == {5}, (convention, sorted(at_40)))
        survivors[include_zero] = at_40[5]
        print(f"{convention}: all 111 pairs with N<40 satisfy the bound; "
              "at N=40 exactly d=5 violates it.")
    return survivors[True]


def verify_cube_bound(all_x_hits):
    fixed = {0, 4, 12, 20, 28, 36}
    generators = {8: (1, 1, 1, 13, 16), 16: (1, 1, 1, 5, 24),
                  24: (1, 1, 1, 5, 8), 32: (1, 1, 1, 5, 8)}
    expected = {frozenset(fixed | {extra}) for extra in generators}
    check(all_x_hits == expected, ("unexpected complements", all_x_hits))
    for extra, witness in generators.items():
        blocked = fixed | {extra}
        check(len(blocked) == 7, blocked)
        check(len(witness) == 5, witness)
        check(subset_sums(40, witness).isdisjoint(blocked), (blocked, witness))
        print(f"Complement {sorted(blocked)} admits the cube {witness} in A.")
    check(subset_sums(40, generators[24]) ==
          {1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16},
          "incorrect published set of subset sums")

    # Every other A of size at least 33 contains x,2x,3x,4x for some x.
    # For each j in {0,1,2,3,4}, at most |B| <= 7 choices of y have y+jx in B.
    # Since 5*7 < 40, some y supplies all the remaining sums for (x,x,x,x,y).
    check(5 * 7 < 40, "translate bound")
    # A of size 32 exists: exclude all multiples of 5. Every five generators
    # in Z/40 project to five residues mod 5, some nonempty subsum of which is 0.
    lower_witness = {x for x in range(40) if x % 5 != 0}
    check(len(lower_witness) == 32, "lower witness cardinality")
    for residues in combinations_with_replacement(range(5), 5):
        check(0 in subset_sums(5, residues), residues)
    print("Maximum 5-cube-free cardinality in Z/40 is 32.")


if __name__ == "__main__":
    verify_cube_bound(verify_minimum())
