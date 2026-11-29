# Fixed-deficit diagonals of A169940

[Journal-format PDF](../papers/binary-polynomial-thickness.pdf) · [Standalone LaTeX source](../papers/binary-polynomial-thickness.tex)

[arXiv-format PDF with AI disclosure](../papers/arxiv/binary-polynomial-thickness.pdf) · [arXiv-format LaTeX source](../papers/arxiv/binary-polynomial-thickness.tex)

**Co-authors and owners** Cole Dexter (@cole-dexter) and GPT 6.2 Astra

For each degree $n$, count binary polynomials with constant coefficient one and leading coefficient one according to the largest coefficient of their square. For each fixed distance $d$ below the maximum possible thickness $n+1$, the count eventually agrees with a polynomial of degree at most $\lfloor d/2\rfloor$ on each parity of $n$. The degree equals this bound except for the identically zero first-deficit diagonal in odd degrees. The paper gives the leading coefficient at every deficit, quadratic formulas on the sixth diagonal and four cubic formulas on the seventh and eighth diagonals. For the sixth diagonal the even formula starts at degree 18 and the odd formula at degree 11. Factoring off the lowest power of $x$ gives an explicit eventual recurrence of minimal order $\lfloor d/2\rfloor+1$ on each parity of every fixed upper diagonal in the related A169950. [Paper](../papers/binary-polynomial-thickness.md) · [OEIS A169940](https://oeis.org/A169940)

## Checking the formal reduction

The Lean file proves `coeff_square_eq`, which connects the ordered-pair count to a polynomial over the natural numbers. The lemma `damage_identity` establishes the exact change in one coefficient on removing any set of exponents. The theorem `centralLarge_eq` reduces the cumulative count to central degrees and a bounded number of omissions. Theorems `entry_eq_exact` and `entry_fixed_deficit` identify the exact count at a given thickness. The lemmas `centeredConstruction` and `offCenterConstruction` prove the thickness of the two families used to establish the matching lower bound. The period, degree, leading coefficient and diagonal formulas are proved in the manuscript by gap and reflection arguments and exact finite enumerations. [Lean proof](../proofs/PolynomialThickness.lean)

The axiom check for each of the eight main declarations returned only `propext`, `Classical.choice`, and `Quot.sound`. Use Lean 4.33.1 with Mathlib pinned at `0df444a360eaa60ab8c11dca51a86af692955474`. From that Mathlib-enabled environment, run the following command with the path to the proof in the research checkout.

```sh
lake env lean -DwarningAsError=true /path/to/research/proofs/PolynomialThickness.lean
```

## Checking the finite enumeration

Run the following commands from the research repository root with Python 3 and a C++20 compiler supporting unsigned 128-bit integers. The Python program marks reflection pairs affected by omissions at each possible central degree. The C++ program directly enumerates up to five missing exponents and computes the resulting coefficient losses. They print identical counts for all 75 inputs, including the six entries at degrees 74 through 79 that specify the eventual quadratics. [Python enumerator](../computations/A169940/orbit_counts.py) · [C++ enumerator](../computations/A169940/check_omissions.cpp)

```sh
python3 computations/A169940/orbit_counts.py > /tmp/a169940-orbits.txt
g++ -std=c++20 -O3 computations/A169940/check_omissions.cpp -o /tmp/a169940-omissions
/tmp/a169940-omissions 5 79 > /tmp/a169940-direct.txt
diff -u /tmp/a169940-orbits.txt /tmp/a169940-direct.txt
```

For deficits six and seven, the C++ program below enumerates supports of exact cost at a witness center and counts each at its leftmost maximizing center. The verification script checks both parities at every admissible degree up to 109 and 139 respectively, tests all four first valid ranges and their preceding exceptions, compares small cases with direct polynomial multiplication, and compares all twenty interpolation and follow-up values with the cumulative set enumerator. [C++ program](../computations/A169940/first_maximum.cpp) · [Verification script](../computations/A169940/verify_cubic_diagonals.py)

```sh
g++ -std=c++20 -O3 computations/A169940/first_maximum.cpp -o /tmp/a169940-first-maximum
python3 computations/A169940/verify_cubic_diagonals.py /tmp/a169940-first-maximum
```

[Research pull request](https://github.com/cole-dexter/research/pull/8)
