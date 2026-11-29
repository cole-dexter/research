# Research note on OEIS A402459

The classification is complete for two-digit shifts. The question of existence in base three at arbitrary length remains open. [Detailed technical note](a402459-two-digit-details.md)

**Co-authors and owners** are Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

[Research PR #4](https://github.com/cole-dexter/research/pull/4) · [Paper](a402459-two-digit-details.md) · [Lean 4 proof](../proofs/OEIS-A402459-two-digit.lean)

For bases at least three, a two-digit positive square remains square after both digits increase precisely in the even bases and in the odd bases congruent to three modulo four starting at 23. On even bases, a finite divisor test determines the least admissible square. Its value divided by the square of the base has liminf zero and limsup one quarter. The paper credits Himesh Neupane for the sequence and its published even-base upper bound. [OEIS A402459](https://oeis.org/A402459)

The proof was checked with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With that Mathlib installation, run the following command from its Lake project.

```sh
lake env lean /absolute/path/to/proofs/OEIS-A402459-two-digit.lean
```

The axiom audit for the classification, divisor formula and integer forms of the limiting bounds reports only `propext`, `Classical.choice` and `Quot.sound`. The unrestricted absence of a ternary solution remains open. Left to Solve records a verified finite result through 128 ternary digits. [Published reduction](https://github.com/lefttosolve2/open-math-agents/pull/31005) · [Finite proof](https://github.com/lefttosolve2/open-math-agents/pull/36859)
