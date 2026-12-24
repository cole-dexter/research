"""Direct exhaustive cross-check, all multiples of six through 120.

For N divisible by six, every violation has complement size at most
N/6 - 1. By the translate argument the complement hits every five-term
multiplier progression. Enumerate those hitting sets, then branch on
the new sums in explicit cubes until all sets are excluded.
"""
from verify import counterexample

for n in range(6,121,6):
    b = counterexample(n, 6)
    if b is not None:
        raise ValueError((n, [x for x in range(n) if b >> x & 1]))
    print("N =",n,"maximum =",5*n//6,flush=True)
