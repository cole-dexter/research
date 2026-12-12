# Enumerations and searches

The [research index](../research-index.md) distinguishes completed results from open questions. The guides below explain which inputs each program covers and where the mathematical argument uses the output.

## A short example

From the repository root, run the [seeded subtraction game calculation](seeded-subtraction-periods/check_periods.py) with Python 3.9 or later.

```sh
python3 -I computations/seeded-subtraction-periods/check_periods.py --max-n 5
```

This checks 15 component periods for the first five parameter values. It also verifies the first three full periods directly, obtaining **7**, **870** and **208,035**. The [paper companion](../papers/seeded-subtraction-periods.md) explains how the general recurrence and asymptotic result are proved.

## Computations accompanying papers

| Project | Code and data | Interpretation |
| --- | --- | --- |
| Planar triangulations | [Bounded lattice searches](planar-triangulation/README.md) | [General proof and separate finite comparisons](../papers/planar-triangulation-inequality.md) |
| Ordered leaf attachment | [Expectation calculations](ola-tree-encodings/verify_ola_expectations.py) | [Formulas and verification](../papers/ola-tree-encodings.md#verification-and-reproduction) |
| Palindromic Hamiltonian words | [Two enumerations and their outputs](palindromic-hamiltonian/) | [Counting argument](../notes/palindromic-hamiltonian-s4.md) · [Lean certificate](../proofs/palindromic-hamiltonian/certificate/README.md) |
| Hamming–Levenshtein gap | [Run and deficit checks](three-run-edit-gap/) | [Three-run theorem and counting formulas](../papers/three-run-hamming-levenshtein.md) |

## Integer sequence investigations

- [A169940](A169940/) explores [binary polynomial thickness](../notes/binary-polynomial-thickness-details.md).
- [A336701](oeis-a336701/) excludes even positive inputs [through 20 quadrillion](../notes/oeis-a336701-even-bound.md).
- [A348514](oeis-a348514/) tests [two restricted families](../notes/oeis-a348514-search.md) for a nonsquarefree term.
- [A349576](oeis-a349576/) checks the [bound on a run of coprime pairs](../notes/oeis-a349576-forced-reset.md).
- [A397501](oeis-a397501/README.md) searches for [equal partitions of Pascal rows](../notes/oeis-a397501-search.md).

For more finite tests see the [verification programs](../checks/README.md).
