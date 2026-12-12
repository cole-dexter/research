"""A uniform bound on the weight of binary continuations in OEIS A392406.

Cole Dexter (@cole-dexter) and GPT-6 via Codex.
The suffix tests are adapted from @ckpxgfnksd-max's termination argument
at https://github.com/lefttosolve2/open-math-agents/pull/110823#issuecomment-7594501403.
Here the first symbol starts a new run. We keep this left boundary and
bound the total weight of the entire generated prefix.
"""
from itertools import groupby


def rho(word):
    return tuple(sum(1 for _ in run) for _, run in groupby(word))


def equal_height(x, y):
    """Sufficient for equal resistance in every common left context."""
    while x != y:
        if not x or not y or x[0] != y[0]:
            return False
        a, b = rho(x), rho(y)
        if len(a) < 2 or len(b) < 2 or a[0] != b[0]:
            return False
        x, y = a[1:], b[1:]
    return True


def possible(w):
    """Tests introduced by the last letter, assuming the prior prefix passed."""
    d = rho(w)
    if d[-1] > 3:
        return False
    if len(d) > 1:
        if d[-1] == 3 and d[-2] != 2:
            return False
        if d[-1] >= 2 and d[-2] == 3:
            return False
    complete = d[:-1]
    if complete[-2:] == (2, 2) and w[-1] == 2:
        return False
    if max(rho(complete), default=0) > 2:
        return False
    interior = rho(complete)[1:-1]
    if max(rho(interior), default=0) > 4:
        return False
    if equal_height(w[:-1], w):
        return False
    if len(w) >= 2 and w[-1] == 2 and equal_height(w[:-2], w[:-1] + (1,)):
        return False
    return True


def main():
    layer = [()]
    counts, maximum, example = [], 0, ()
    while layer:
        layer = [
            w + (a,) for w in layer for a in (1, 2) if possible(w + (a,))
        ]
        counts.append(len(layer))
        for w in layer:
            if sum(w) > maximum:
                maximum, example = sum(w), w
    print("Survivors by length", *counts)
    print("Maximum weight", maximum)
    print("One surviving word of that weight", "".join(map(str, example)))
    assert len(counts) == 35 and maximum == 48


if __name__ == "__main__":
    main()
