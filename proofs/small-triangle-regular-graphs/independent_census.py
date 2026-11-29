#!/usr/bin/env python3
"""Independent classification, using only Python's standard library.

Usage: python3 independent_census.py [Graph8_17.json]
Optional input is a 15-by-15 adjacency matrix for the (8,17) graph.
"""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys


def canonical(rows):
    """Isomorphism-invariant rows by equitable refinement and individualization."""
    def visit(cells):
        while True:
            masks = [sum(1 << u for u in cell) for cell in cells]
            new = []
            for cell in cells:
                signatures = {}
                for v in cell:
                    sig = tuple((rows[v] & mask).bit_count() for mask in masks)
                    signatures.setdefault(sig, []).append(v)
                new.extend(tuple(signatures[key]) for key in sorted(signatures))
            if len(new) == len(cells):
                break
            cells = tuple(new)
        choices = [(len(cell), i) for i, cell in enumerate(cells) if len(cell) > 1]
        if not choices:
            order = [v for v, in cells]
            return tuple(sum(((rows[v] >> u) & 1) << j for j, u in enumerate(order)) for v in order)
        _, i = min(choices)
        cell = cells[i]
        reps = []
        candidates = []
        for v in cell:
            # The transposition of two vertices with identical outside rows fixes the graph.
            if any((rows[v] ^ rows[u]) & ~((1 << v) | (1 << u)) == 0 for u in reps):
                continue
            reps.append(v)
            split = ((v,), tuple(x for x in cell if x != v))
            candidates.append(visit(cells[:i] + split + cells[i + 1:]))
        return min(candidates)

    return visit((tuple(range(len(rows))),))


def supports():
    # Every connected graph of order >1 has a vertex whose deletion leaves it connected.
    connected = {1: {(0,)}}
    for n in range(1, 10):
        next_level = set()
        for graph in connected[n]:
            avail = [i for i, row in enumerate(graph) if row.bit_count() < 3]
            for degree in (1, 2, 3):
                for chosen in combinations(avail, degree):
                    mask = sum(1 << i for i in chosen)
                    if any(graph[i] & mask for i in chosen):
                        continue
                    rows = tuple(row | (((mask >> i) & 1) << n) for i, row in enumerate(graph)) + (mask,)
                    if n == 9 and any(row.bit_count() < 2 for row in rows):
                        continue
                    next_level.add(canonical(rows))
        connected[n + 1] = next_level
    result = set(connected[10])
    # Every triangle-free component of minimum degree two has at least four vertices.
    for m in (4, 5):
        for left in connected[m]:
            if any(row.bit_count() < 2 for row in left):
                continue
            for right in connected[10-m]:
                if all(row.bit_count() >= 2 for row in right):
                    result.add(canonical(left + tuple(row << m for row in right)))
    return result


def multiplicities(g):
    edges = [(i, j) for i, j in combinations(range(10), 2) if g[i] >> j & 1]
    low = {i for i in range(10) if g[i].bit_count() == 2}
    options = [e for e in edges if all(v in low for v in e)]
    for doubled in combinations(options, len(low) // 2):
        if {v for e in doubled for v in e} == low:
            yield edges + list(doubled)


def completions(edges):
    def pair(x, y):
        return (x, y) if x < y else (y, x)

    n = len(edges)
    present = {p for p in combinations(range(n), 2) if set(edges[p[0]]) & set(edges[p[1]])}
    possible = [(x, y) for x, y in combinations(range(n), 2) if (x, y) not in present
                and not any(pair(x, k) in present and pair(y, k) in present for k in range(n))]
    degrees = Counter(v for e in present for v in e)
    need = [6 - degrees[v] for v in range(n)]
    options = [[i for i, e in enumerate(possible) if v in e] for v in range(n)]

    def visit(i):
        if any(need[v] < 0 or need[v] > sum(j >= i for j in options[v]) for v in range(n)):
            return
        if i == len(possible):
            yield tuple(sum(1 << j for j in range(n) if pair(k, j) in present) for k in range(n))
            return
        x, y = possible[i]
        yield from visit(i + 1)
        if not any(pair(x, k) in present and pair(y, k) in present for k in range(n)):
            need[x] -= 1
            need[y] -= 1
            present.add((x, y))
            yield from visit(i + 1)
            present.remove((x, y))
            need[x] += 1
            need[y] += 1

    yield from visit(0)


def main():
    target = None
    if len(sys.argv) > 1:
        matrix = json.loads(Path(sys.argv[1]).read_text())
        target = canonical(tuple(sum(1 << j for j, val in enumerate(row) if j != i and not val)
                                 for i, row in enumerate(matrix)))
    graphs = supports()
    patterns = 0
    hits = 0
    for g in graphs:
        for edges in multiplicities(g):
            patterns += 1
            for result in completions(edges):
                hits += 1
                if target is not None:
                    assert canonical(result) == target
    print("support graphs", len(graphs))
    print("candidate multiplicity assignments", patterns)
    print("completions before isomorphism reduction", hits)
    if target is not None:
        assert hits == 1
        print("the unique completion is isomorphic to the supplied graph's complement")


if __name__ == '__main__':
    main()
