"""Finite replay of the crossing law and trapezoidal lower bound."""

from fractions import Fraction
from itertools import product


def path_score(horizontal, vertical, width_x, width_y):
    events = [(time, "x") for time in horizontal] + [(time, "y") for time in vertical]
    x = y = 0
    score = Fraction()
    columns = [0 for _ in width_x]
    rows = [0 for _ in width_y]
    for _, direction in sorted(events):
        previous = width_x[x] + width_y[y]
        if direction == "x":
            rows[y] += 1
            x += 1
        else:
            columns[x] += 1
            y += 1
        score += Fraction(previous + width_x[x] + width_y[y], 2)
    return columns, rows, score


def trapezoid(profile):
    return sum(Fraction(a + b, 2) for a, b in zip(profile, profile[1:]))


def check(r, s):
    width_x = [(-1)**i * (i+2) for i in range(r+1)]
    width_y = [(j*j+1) % 7 - 3 for j in range(s+1)]
    columns = [0]*(r+1)
    rows = [0]*(s+1)
    scores = []
    for h, v, tie in product(range(s), range(r), range(2)):
        clocks_x = [2*(k*s+h)+tie for k in range(r)]
        clocks_y = [2*(k*r+v)+(1-tie) for k in range(s)]
        col, row, score = path_score(clocks_x, clocks_y, width_x, width_y)
        columns = [a+b for a, b in zip(columns, col)]
        rows = [a+b for a, b in zip(rows, row)]
        scores.append(score)
    expected_columns = [s*s if i in (0,r) else 2*s*s for i in range(r+1)]
    expected_rows = [r*r if j in (0,s) else 2*r*r for j in range(s+1)]
    expected_score = (1+Fraction(s,r))*trapezoid(width_x)+(1+Fraction(r,s))*trapezoid(width_y)
    if columns != expected_columns or rows != expected_rows:
        raise ValueError(f"Crossing counts disagree for {r=}, {s=}")
    if sum(scores)/len(scores) != expected_score or max(scores) < expected_score:
        raise ValueError(f"Path weight identity disagrees for {r=}, {s=}")
    return len(scores)


if __name__ == "__main__":
    grids = list(product(range(1, 11), repeat=2))
    total = sum(check(r, s) for r, s in grids)
    print(f"Checked {len(grids)} grids and {total} offset paths using exact rational arithmetic.")
