"""Enumerate degree-six complements via incidence supports, using a SAT encoding.

Run with graph6 output of geng -q -t -d2 -D3 10 and the path to CaDiCaL.
The only satisfying completion must agree with the frozen graph up to labeling.
"""

import argparse
import itertools
import json
import subprocess
import tempfile
from pathlib import Path


def decode_support(record):
    assert record[0] - 63 == 10
    stream = (bit for byte in record[1:] for bit in f"{byte-63:06b}")
    return [(i, j) for j in range(10) for i in range(j) if next(stream) == "1"]


def incidence_types(support):
    """Each degree-two vertex needs one repeated incidence edge."""
    degrees = [sum(i in edge for edge in support) for i in range(10)]
    assert set(degrees) <= {2, 3}
    deficient = {i for i, degree in enumerate(degrees) if degree == 2}
    choices = [edge for edge in support if set(edge) <= deficient]
    for matching in itertools.combinations(choices, len(deficient)//2):
        ends = sorted(v for edge in matching for v in edge)
        if ends == sorted(deficient):
            yield support + list(matching)


def completion_formula(incidences):
    """Variables are the extra edges. The clauses enforce degrees and exclude new triangles."""
    vertices = range(15)
    pairs = list(itertools.combinations(vertices, 2))
    base = {pair for pair in pairs if set(incidences[pair[0]]) & set(incidences[pair[1]])}
    variables = {edge: i + 1 for i, edge in enumerate(e for e in pairs if e not in base)}
    clauses = []
    for v in vertices:
        choices = [var for edge, var in variables.items() if v in edge]
        need = 6 - sum(v in edge for edge in base)
        assert 0 <= need <= len(choices)
        clauses.extend(tuple(-u for u in group) for group in itertools.combinations(choices, need+1))
        clauses.extend(itertools.combinations(choices, len(choices)-need+1))
    for triple in itertools.combinations(vertices, 3):
        extras = [variables[edge] for edge in itertools.combinations(triple, 2) if edge in variables]
        if extras:
            clauses.append(tuple(-var for var in extras))
    return base, variables, clauses


def satisfying_edges(solver, tmpdir, incidences):
    base, variables, clauses = completion_formula(incidences)
    path = tmpdir / "completion.cnf"
    while True:
        with path.open("w", encoding="ascii") as cnf:
            print("p cnf", len(variables), len(clauses), file=cnf)
            for clause in clauses:
                print(*clause, 0, file=cnf)
        run = subprocess.run([solver, "--quiet", str(path)], capture_output=True, text=True)
        if run.returncode == 20 and "s UNSATISFIABLE" in run.stdout:
            return
        if run.returncode != 10 or "s SATISFIABLE" not in run.stdout:
            raise RuntimeError(f"unexpected solver exit {run.returncode}: {run.stderr}")
        model = {int(word) for line in run.stdout.splitlines() if line.startswith("v ")
                 for word in line.split()[1:] if int(word) != 0}
        assert all((v in model) != (-v in model) for v in variables.values())
        yield base | {edge for edge, var in variables.items() if var in model}
        clauses.append(tuple(-v for v in model))


def isomorphic_to_frozen_complement(edges):
    matrix = json.loads(Path(__file__).with_name("Graph8_17.json").read_text())
    frozen = [{j for j, bit in enumerate(row) if j != i and not bit} for i, row in enumerate(matrix)]
    trial = [{j for j in range(15) if tuple(sorted((i, j))) in edges} for i in range(15)]

    def signature(rows, i):
        return sorted(len(rows[i] & rows[j]) for j in rows[i])

    matches = {i: {j for j in range(15) if signature(trial, i) == signature(frozen, j)}
               for i in range(15)}

    def extend(partial):
        if len(partial) == 15:
            return True
        choices = {i: [j for j in matches[i] if j not in partial.values()
                       and all((v in trial[i]) == (w in frozen[j]) for v, w in partial.items())]
                   for i in matches if i not in partial}
        i = min(choices, key=lambda v: len(choices[v]))
        for j in choices[i]:
            partial[i] = j
            if extend(partial):
                return True
            del partial[i]
        return False

    return extend({})


def check_ladder_description():
    rim = [{i, (i+1) % 10} for i in range(10)]
    rungs = [{i, i+5} for i in range(5)]
    ladder = rim + rungs
    line = {(i, j) for i, j in itertools.combinations(range(15), 2) if ladder[i] & ladder[j]}
    rim_cycle = {tuple(sorted((i, (i+3) % 10))) for i in range(10)}
    rung_cycle = {tuple(sorted((10+j, 10 + (j+2) % 5))) for j in range(5)}
    assert isomorphic_to_frozen_complement(line | rim_cycle | rung_cycle)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("supports", type=Path)
    parser.add_argument("--solver", default="cadical")
    args = parser.parse_args()
    check_ladder_description()
    records = args.supports.read_bytes().splitlines()
    assert len(records) == 167 and len(set(records)) == 167
    count = hits = 0
    with tempfile.TemporaryDirectory() as work:
        for record in records:
            for incidences in incidence_types(decode_support(record)):
                count += 1
                for edges in satisfying_edges(args.solver, Path(work), incidences):
                    assert len(edges) == 45
                    hits += 1
                    assert isomorphic_to_frozen_complement(edges)
                    print(f"Completion from support {record.decode()}")
    assert (count, hits) == (38, 1)
    print(f"{len(records)} supports, {count} incidence multigraphs, {hits} completion")


if __name__ == "__main__":
    main()
