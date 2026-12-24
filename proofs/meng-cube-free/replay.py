"""Run the set algorithm printed in the paper alongside the bitset verifier."""
from pathlib import Path
from dimensions import enumerate_cubes, check, upper_bound, check_six


def replay():
    upper_bound()
    check_six()
    text = (Path(__file__).resolve().parents[2] / "papers/meng-cube-free.tex").read_text()
    code = text.split(r"\label{thm:72}", 1)[1].split(r"\begin{verbatim}", 1)[1].split(r"\end{verbatim}", 1)[0]
    # Verify the actual program in the TeX source is the expected algorithm.
    expected = """B = {0, 6, 24, 30, 36, 42, 48, 66}
count = [0] * 9
def visit(k, lo, S):
    count[k] += 1
    if k == 8:
        return
    for x in range(lo, 72):
        T = {(s + x) % 72 for s in S}
        if T.isdisjoint(B):
            visit(k + 1, x, S | T)
visit(0, 0, {0})
print(count)"""
    check(code.strip() == expected, "Paper code changed")
    cases = [(4*r, r+1, {0, r, 3*r}) for r in (4,6,8,10)]
    cases.append((72,8,{0,6,24,30,36,42,48,66}))
    for (n,h,b), penultimate in zip(cases, (80,236,784,1472,2040)):
        count = [0] * (h+1)
        def visit(k, lo, S):
            count[k] += 1
            if k == h:
                return
            for x in range(lo, n):
                T = {(s + x) % n for s in S}
                if T.isdisjoint(b):
                    visit(k + 1, x, S | T)
        visit(0, 0, {0})
        check(count == enumerate_cubes(n,h,b), (n,count))
        check(count[-2:] == [penultimate,0], (n,count))
        print(n,h,count,flush=True)


if __name__ == '__main__':
    replay()
