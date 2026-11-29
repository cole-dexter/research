# Verification of the A402459 ternary divisor sieve

The divisor conditions give a sieve for ternary square shifts. Existence at arbitrary length remains open. [Detailed technical note](a402459-ternary-divisor-sieve-details.md)

**Co-authors and owners** are Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

[Research PR #7](https://github.com/cole-dexter/research/pull/7) · [Paper](a402459-ternary-divisor-sieve-details.md) · [Lean 4 proof](../proofs/OEIS-A402459-ternary-sieve.lean)

If a positive ternary square remains a square when each digit increases by one, then the difference between the two roots passes the proof's test modulo every power of three up to the digit length. The finite sets of admissible residues have exact cardinalities proved for every depth. The fraction of unit residue classes that passes tends to zero. Determining whether an actual repunit divisor passes every required condition remains open. [OEIS conjecture](https://oeis.org/A402459) · [Prior finite result through 128 digits](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a402459.R1.H1.lean)

## Reproducing the check

Use Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. From the corresponding Lake project run the following command, supplying the checkout path.

```sh
lake env lean /absolute/path/to/proofs/OEIS-A402459-ternary-sieve.lean
```

The axiom audit of the square-shift obstruction, cardinality formulas, bound and depth-32 example reports only `propext`, `Classical.choice` and `Quot.sound`. A direct enumeration at depths one through ten independently gives 2, 6, 18, 42, 102, 222, 498, 1050, 2262 and 4686 surviving classes.
