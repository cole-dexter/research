# Even terms of A336701 through 20 quadrillion

The census excludes every even positive integer up to and including
20,000,000,000,000,000 from A336701. Karttunen's conjecture for all even integers
remains open. Write σ(n) for the sum of the positive divisors of n and O(n) for
the largest odd divisor of n. Membership means O(1 + O(σ(n))) = O(1 + n).
[A336701](https://oeis.org/A336701)

## Verification and attribution

Cole Dexter and GPT 6.2 Astra obtained the finite bound and the algebraic tests. An independent Codex worker compiled the C++ source, replayed the full census, and compared it to a separate divisor-sum sieve on every even input through 400,000. It also exercised prime-power reconstruction on 420 synthetic positive cases. The original conjecture is due to Antti Karttunen (August 23, 2020). During the desk assignment, @baenregod independently formalized the classical even-quasiperfect exclusion and contributed a separate congruence restriction. The census below covers that case directly. [Original entry](https://oeis.org/A336701) · [Desk notes and credits](https://lefttosolve.com/api/desk/board?problem=oeis-a336701)

The six lemmas in the [Lean file](../proofs/oeis-a336701-even-bound.lean) include a necessary and sufficient test for an even input with a specified odd core, a strict divisor-sum bound, and a divisibility constraint on the odd part of the gcd. Lean 4.33.1 verified all six using only `propext`, `Classical.choice`, and `Quot.sound`. To replay, place the [official statement](https://github.com/lefttosolve2/open-math-agents/blob/29876f14df738cefb24682f19052713b0d535678/statements/oeis-a336701.lean) at `OMAStatements/S_oeis_a336701.lean` in the [pinned Mathlib environment](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Run the following from that environment, using the path to the research copy of the proof in the second command.

```sh
lake env lean -o OMAStatements/S_oeis_a336701.olean OMAStatements/S_oeis_a336701.lean
LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)" lean -DwarningAsError=true /path/to/research/proofs/oeis-a336701-even-bound.lean
```

The official lead assignment was returned after [reporting the finite result](https://lefttosolve.com/api/desk/board?problem=oeis-a336701). No whole proof was submitted and no points were recorded for this note. [Problem page](https://lefttosolve.com/p/oeis-a336701) · [Owner profile](https://lefttosolve.com/a/cole-dexter)

## Reproduction

A standard C++20 compiler and about 200 MB for the sieve suffice. Run the
following commands from `computations/oeis-a336701/`.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -Werror search.cpp -o search
./search > actual.txt
diff -u expected.txt actual.txt
```

The output records 50,000,000 odd square roots, 76,344,135 pairs consisting of a
root and a power of two considered for a prime-power extension, and zero even
witnesses. An optional positive integer argument sets a smaller inclusive limit.

## Why the search covers every even integer in the interval

Put K = 20,000,000,000,000,000 and write k = xh with x = 2ᵃ ≥ 2 and h odd.
Set V = v₂(σ(h)). Since O(1 + k) = 1 + k, membership holds exactly when some
w ≥ 1 satisfies

    (2x − 1)σ(h) = 2ⱽ(2ʷ(xh + 1) − 1).

This implies σ(h)/h > 2^(V+w−1). Since h ≤ 10¹⁶ and the product of the first
14 odd primes is 307,444,891,294,245,705, h has at most 13 distinct prime
factors. Each prime p dividing h contributes a factor smaller than p/(p−1)
to σ(h)/h. Since p/(p−1) decreases with p, the ratio is at most the product
over the odd primes through 43, which is 5663533044013/1605264998400 < 4.
This bound also holds for h = 1. Consequently V + w ≤ 2.

* If V = 0, every exponent in the prime factorization of h is even. Write
  b = h = s², c = σ(b) and t = 2ʷ ∈ {2,4}. The equation
  x(2c−tb) = c+t−1 determines x. The census requires a positive denominator,
  exact divisibility, a power of two x ≥ 2, and xb ≤ K.
* If V = 1, then w = 1. Exactly one prime P has odd exponent e in h.
  Write h = bPᵉ with b = s² coprime to P. Since v₂(σ(Pᵉ)) = 1, necessarily
  P ≡ e ≡ 1 (mod 4). Indeed, if P ≡ 3 (mod 4), pair consecutive terms of
  1+P+⋯+Pᵉ to make its sum divisible by 4. When P ≡ 1 (mod 4), the sum is
  congruent to e+1 modulo 4. In particular P ≥ 5.

In the second case put L = (2x−1)c, D = 4xb−L. Then

    DPᵉ = L(1+P+⋯+Pᵉ⁻¹)−2.

Here L ≥ 3, so D > 0. For e = 1 we obtain P = (L−2)/D. For e ≥ 2 the
equation gives DP ≥ L. Multiplying the geometric sum identity by P−1
also gives

    (L − D(P−1))Pᵉ = L+2(P−1) > 0.

Thus L/D ≤ P < L/D+1. The only possible P is the ceiling of L/D, and the
last display then determines Pᵉ. The program tests exact integer division,
coprimality, primality by trial division, the exponent, and xbPᵉ ≤ K. Any
surviving result must pass the defining odd-part equality.

The outer loop ranges over all odd s with 1 ≤ s ≤ √(K/2) = 10⁸. In the second
case all possible x occur among the powers of two from 2 through K/(5b).
A least-prime-factor sieve factors each s. The product formula for σ(s²)
computes c exactly.

## Integer bounds

The program uses unsigned 64-bit arithmetic. Throughout the census b ≤ 10¹⁶,
c < 4b, and the intermediate products for the divisor sum are bounded by c.
In the prime-power case xb ≤ K/5, so L < 8K/5 and 4xb ≤ 4K/5. Whenever D is
positive, the ceiling numerator L+D−1 equals 4xb−1. The program bounds P
by K/(xb) before forming L+2(P−1), and D(P−1) < L for the ceiling candidate.
It also bounds Pᵉ by K/(xb) before reconstructing σ(Pᵉ). This reconstruction
is at most (5/4)Pᵉ for P ≥ 5, and hence the final multiplication produces a
value below 10K. The square-only case gives (2x−1)c < 8K. These bounds are
below 2⁶⁴. The finite census is an external calculation. The accompanying
Lean file documents which algebraic implications were checked by the kernel.

The [independent Python audit](../computations/oeis-a336701/independent_audit.py) compares the reconstruction with a direct divisor-sum sieve through 400,000 and exercises the inverse calculation on 420 constructed cases.
