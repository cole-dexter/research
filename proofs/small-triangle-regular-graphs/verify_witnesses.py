"""Recount the frozen witness matrices and optional Royle–Holt order-18 archive."""

import argparse
import gzip
import hashlib
import json
import re
import tarfile
from collections import deque
from itertools import combinations
from pathlib import Path

CASES = (
    (8, 17, 15, "SmallWitness15"),
    (9, 17, 18, "SmallWitness9_17"),
    (10, 23, 18, "SmallWitness10_23"),
)
ARCHIVE_ROWS = {(9, 17): [35, 36, 44, 47], (10, 23): [31, 41]}


def triangle_degrees(rows):
    counts = [0] * len(rows)
    for u, v, w in combinations(range(len(rows)), 3):
        if v in rows[u] and w in rows[u] and w in rows[v]:
            for vertex in (u, v, w):
                counts[vertex] += 1
    return counts


def diameter(rows):
    worst = 0
    for start in range(len(rows)):
        distance = {start: 0}
        queue = deque([start])
        while queue:
            v = queue.popleft()
            for w in rows[v] - distance.keys():
                distance[w] = distance[v] + 1
                queue.append(w)
        assert len(distance) == len(rows)
        worst = max(worst, max(distance.values()))
    return worst


def check_matrix(proofs, r, c, n, module):
    matrix = json.loads((proofs / f"Graph{r}_{c}.json").read_text())
    assert len(matrix) == n and all(len(line) == n for line in matrix)
    for i, line in enumerate(matrix):
        assert all(x in (0, 1) for x in line)
        assert not line[i] and all(x == matrix[j][i] for j, x in enumerate(line))
    rows = [{j for j, x in enumerate(line) if x} for line in matrix]
    lean_source = (proofs / f"{module}.lean").read_text()
    numbers = re.search(r"#\[([0-9, ]+)\]", lean_source)
    assert numbers
    bits = [int(x) for x in numbers[1].split(",")]
    assert bits == [sum(1 << j for j in line) for line in rows]
    triangles = triangle_degrees(rows)
    assert set(map(len, rows)) == {r} and set(triangles) == {c}
    assert diameter(rows) == 2
    signatures = {tuple(sorted(len(ns & rows[j]) for j in ns)) for ns in rows}
    assert len(signatures) > 1
    print(f"({r},{c}): n={n}, edges={n*r//2}, triangles={sum(triangles)//3}, "
          f"diameter=2, incident signatures={len(signatures)}")


def decode_graph6(record):
    """An order below 63 uses one header byte and six adjacency bits per byte."""
    n = record[0] - 63
    assert 0 <= n < 63 and len(record) == 1 + (n*(n-1)//2 + 5)//6
    bits = ((byte-63) >> i & 1 for byte in record[1:] for i in reversed(range(6)))
    rows = [set() for _ in range(n)]
    for v in range(n):
        for u in range(v):
            if next(bits):
                rows[u].add(v)
                rows[v].add(u)
    return rows


def check_archive(path):
    assert hashlib.md5(path.read_bytes()).hexdigest() == "5e99779d9b7ea2165f1172bc897fa1e6"
    with tarfile.open(path) as archive:
        for (degree, target), expected in ARCHIVE_ROWS.items():
            name = f"alltrans18_k={degree:02d}.gz"
            stream = archive.extractfile(name)
            assert stream is not None
            lines = gzip.decompress(stream.read()).splitlines()
            matches = []
            for i, line in enumerate(lines, 1):
                rows = decode_graph6(line)
                assert len(rows) == 18 and set(map(len, rows)) == {degree}
                counts = triangle_degrees(rows)
                assert len(set(counts)) == 1
                if counts[0] == target:
                    matches.append(i)
            assert matches == expected
            print(f"{name}: rows {', '.join(map(str, matches))} have c={target}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proofs", type=Path, help="directory containing Graph8_17.json and Lean sources")
    parser.add_argument("--archive", type=Path, help="Royle–Holt alltrans18.tar, Zenodo 4010122")
    args = parser.parse_args()
    for case in CASES:
        check_matrix(args.proofs, *case)
    if args.archive:
        check_archive(args.archive)
