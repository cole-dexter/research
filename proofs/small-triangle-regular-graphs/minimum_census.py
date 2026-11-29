#!/usr/bin/env python3
"""Count completions of the cubic triangle-incidence multigraph on ten vertices.

Usage: python3 minimum_census.py geng
The argument names the nauty graph generator, which may be called nauty-geng.
"""
from collections import Counter
from itertools import combinations
import subprocess
import sys


def edges_graph6(data):
    """Decode edges of a graph6 record with at most 62 vertices."""
    n = data[0] - 63
    for j in range(n):
        for i in range(j):
            k = j * (j - 1) // 2 + i
            if (data[1 + k // 6] - 63) & (1 << (5 - k % 6)):
                yield i, j


def match_support(vertices, edges):
    """Each degree-two vertex needs exactly one incident edge doubled."""
    if not vertices:
        yield []
        return
    x = min(vertices)
    for y in sorted(vertices - {x}):
        if (x, y) in edges:
            for rest in match_support(vertices - {x, y}, edges):
                yield [(x, y), *rest]


def completions(line_rows):
    """Add enough adjacencies at the next vertex without forming new triangles."""
    rows = line_rows.copy()
    n = len(rows)
    need = [6 - row.bit_count() for row in rows]

    def visit():
        feasible = {}
        for i in range(n):
            if need[i]:
                feasible[i] = [
                    j for j in range(n) if j != i and need[j]
                    and not (rows[i] >> j & 1) and not (rows[i] & rows[j])
                ]
        if not feasible:
            yield tuple(rows)
            return
        i = min(feasible, key=lambda i: len(feasible[i]) - need[i])
        quota = need[i]
        for neighbors in combinations(feasible[i], quota):
            if any(rows[x] >> y & 1 for x, y in combinations(neighbors, 2)):
                continue
            for j in neighbors:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
                need[j] -= 1
            need[i] = 0
            yield from visit()
            need[i] = quota
            for j in neighbors:
                rows[i] ^= 1 << j
                rows[j] ^= 1 << i
                need[j] += 1

    yield from visit()


def main():
    data = subprocess.check_output([sys.argv[1], '-q', '-t', '-d2', '-D3', '10'])
    supports = data.splitlines()
    patterns = 0
    ncomplete = 0
    for raw in supports:
        edges = list(edges_graph6(raw))
        degree = Counter(x for e in edges for x in e)
        deficient = {v for v in range(10) if degree[v] == 2}
        for extra in match_support(deficient, set(edges)):
            patterns += 1
            copies = edges + extra
            assert len(copies) == 15
            rows = [
                sum(1 << j for j, f in enumerate(copies) if i != j and (e[0] in f or e[1] in f))
                for i, e in enumerate(copies)
            ]
            for result in completions(rows):
                for v, row in enumerate(result):
                    neighbors = [j for j in range(15) if row >> j & 1]
                    assert len(neighbors) == 6 and not (row >> v & 1)
                    assert sum(result[x] >> y & 1 for x, y in combinations(neighbors, 2)) == 2
                ncomplete += 1
                print("complement support", raw.decode(), "doubled", extra, "rows", *result)
    print("support graphs", len(supports))
    print("candidate multiplicity assignments", patterns)
    print("completions before isomorphism reduction", ncomplete)


if __name__ == '__main__':
    main()
