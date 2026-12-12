# Recurrence certificates

The [bounded-displacement paper](../papers/bounded-displacement-recurrence-orders.md) counts permutations satisfying $1\le |\pi(i)-i|\le k$ at every position. These files support the determination of the least possible order of an eventual rational recurrence.

| Width $k$ | Order | Padé coefficients | Verification |
| --- | ---: | --- | --- |
| 7 | 1,780 | [k7-pade.txt](bounded-displacement/k7-pade.txt) | [Lean theorem](../proofs/BoundedDisplacementMinimalSeven.lean) and independent C++ checks |
| 8 | 6,563 | [k8-pade.txt](bounded-displacement/k8-pade.txt) | Written proof and C++ checks |
| 9 | 24,566 | [k9-pade.txt](bounded-displacement/k9-pade.txt) | Written proof and C++ checks |

## How to verify a certificate

Follow the [reproduction instructions](../notes/bounded-displacement-recurrence-orders.md#reproduce-the-finite-calculations) from the repository root with a C++20 compiler. Each text file stores the coefficients of the numerator on the first line and the denominator on the second, in ascending degree.

1. The [direct transfer](bounded-displacement/transfer.cpp) and [paired transfer](bounded-displacement/paired_transfer.cpp) generate the same sequence prefix modulo 65,521.
2. The [fraction checker](bounded-displacement/check_fraction.cpp) compares the coefficients and tests coprimality. The guide lists the expected residues.
3. For width seven, a separate [Hankel determinant computation](bounded-displacement/hankel.cpp) gives 38,307 modulo 65,521. The [Lean instructions](../notes/bounded-displacement-recurrence-orders.md#lean-verification) explain the formal proof.

For the separate enumeration of palindromic Hamiltonian words, see the [certificate and replay guide](../proofs/palindromic-hamiltonian/certificate/README.md). Other finite calculations are listed under [checks](../checks/README.md) and [computations](../computations/README.md).
