"""Compare the compiled row evaluator with an independent orientation-based oracle."""

from oracle_geometry import borders, hull, row, T, union
from pathlib import Path
import random, re, subprocess

rng = random.Random(781593)
test = []
G = {(x, y) for x in range(4) for y in range(3)}
P = sorted(G)
for k in range(1, 4096):
    A = {p for i, p in enumerate(P) if k >> i & 1}
    if min(y for x, y in A) != 0 or len(hull(A)) < 3:
        continue
    test.append((A, {(0, 0), (1, 0), (0, 1)}))
for _ in range(500):
    A = {(0, 0), (2, 0), (1, 2)} | {
        (rng.randrange(11), rng.randrange(6)) for _ in range(14)
    }
    B = {(0, 0), (0, 1), (1, 1)} | {
        (rng.randrange(8), rng.randrange(5)) for _ in range(10)
    }
    test.append((A, B))
buf = "".join(" ".join(map(str, row(A) + row(B))) + "\n" for A, B in test)
ans = subprocess.run(
    ["./oracle"], input=buf, text=True, capture_output=True, check=True
).stdout.splitlines()
for (A, B), s in zip(test, ans, strict=True):
    t = list(map(int, s.split()))
    C = union(A, B)
    I, E = borders(A, True)
    exp = {p for p in I - A if union({p}, B) <= C}
    assert t == [T(A), T(B), T(C)] + row(I) + row(E) + row(exp), (A, B, t)
print(
    "coordinates, exact hull classifications, Minkowski sums, and admissible additions checked for",
    len(test),
    "pairs",
)
for f in ("small.log", "rows.log", "holes.log"):
    if not Path(f).is_file():
        continue
    text = Path(f).read_text()
    if "\nA " not in text:
        continue
    th = list(map(int, re.search(r" T (\d+) (\d+) (\d+)", text).groups()))
    Aa, Bb = text.split("\nA ")[1].split("\nB ")

    def parse(ss):
        return {tuple(map(int, t)) for t in re.findall(r"\((\d+),(\d+)\)", ss)}

    A, B = parse(Aa), parse(Bb)
    assert [T(A), T(B), T(union(A, B))] == th
    print(f, "independent extremal counts", th)


def census(name):
    line = next(
        s
        for s in Path(name + ".log").read_text().splitlines()
        if s.startswith("seeds ")
    )
    return tuple(
        map(
            int,
            re.match(
                r"seeds (\d+) completed-pairs (\d+) admitting-additions (\d+) conflicts (\d+) multi (\d+) equal (\d+)",
                line,
            ).groups(),
        )
    )


assert census("small") == (2140352, 2140352, 1092021, 0, 0, 0)
assert census("rows") == (1899824, 1901336, 1784985, 374, 69, 4)
assert census("holes") == (4379111, 4379498, 1107937, 387, 0, 6004)
