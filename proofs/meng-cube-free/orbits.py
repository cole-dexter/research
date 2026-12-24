"""Reproduce the classification of extremal complements in Z/72Z."""
from math import gcd
from dimensions import check, enumerate_cubes

N = 72
COMMON = {0, 6, 30, 42, 66}
CASES = [
    ((9, 12, 48), 8, (1, 1, 1, 1, 1, 13, 18, 18)),
    ((9, 24, 48), 4, (1, 1, 1, 1, 1, 13, 18, 18)),
    ((12, 18, 48), 4, (1, 1, 53, 53, 53, 53, 53, 58)),
    ((12, 36, 48), 2, None),
    ((18, 24, 48), 2, (1, 1, 1, 1, 1, 50, 53, 53)),
    ((24, 36, 48), 1, None),
]


def blockers():
    edges = {frozenset(j*x % N for j in range(1,8)) for x in range(N)}
    found = set()

    def visit(chosen, remaining):
        if not remaining:
            check(len(chosen) == 8, chosen)
            found.add(chosen)
        elif len(chosen) < 8:
            for y in remaining[0]:
                visit(chosen | {y}, [e for e in remaining if y not in e])

    visit(frozenset(), sorted(edges, key=lambda e: (len(e), sorted(e))))
    return found


def main():
    candidates = blockers()
    check(len(candidates) == 21, candidates)
    solutions = set()
    for triple, size, witness in CASES:
        missing = COMMON | set(triple)
        orbit = {frozenset(u*x % N for x in missing)
                 for u in range(1,N) if gcd(u,N) == 1}
        check(len(orbit) == size and orbit <= candidates, orbit)
        candidates -= orbit
        if witness is None:
            counts = enumerate_cubes(N,8,missing)
            print(triple, size, counts)
            solutions.update(orbit)
        else:
            check(len(witness) == 8, witness)
            for mask in range(1,256):
                total = sum(x for j,x in enumerate(witness) if mask & (1<<j))
                check(total % N not in missing, (mask, witness))
            print(triple, size, "contains an eight-cube")
    check(not candidates and len(solutions) == 3, candidates)
    for s in sorted(map(sorted,solutions)):
        print("Extremal complement:", s)


if __name__ == "__main__":
    main()
