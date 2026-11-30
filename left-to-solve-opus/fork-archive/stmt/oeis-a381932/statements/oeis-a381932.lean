import Mathlib

/-!
# A381932: numerators of the coefficients of the iterated exponential

Source: https://oeis.org/A381932

Name (from the entry): Triangular array T(n, k) read by rows: denominators of the coefficients
for the iterated exponential F^{r}(x) = x + Sum_{n>=1} x^(n+1)*Sum_{k=1..n}
r^(n+1-k)*T(n, k)/A381931(n, k) with F^{1}(x) = exp(x)-1 and F^{2}(x) = exp(exp(x)-1)-1.

Conjecture (formula section of the entry): Conjecture: abs(T(n, 2)) = A064169(n - 1).

Here A064169(m) = numerator - denominator of the m-th harmonic number 1 + 1/2 + ... + 1/m
(offset 1, A064169(1) = 0, A064169(2) = 1, A064169(3) = 5, A064169(4) = 13, ...).

Formalization notes.
* `iterExp k` is the k-fold iterate F^{k} of exp(x) - 1 as a formal power series over the
  rationals: F^{0}(x) = x and F^{k+1}(x) = exp(F^{k}(x)) - 1. For a series g with zero
  constant term, exp(g) - 1 = Sum_{j>=1} g^j/j!, and only j <= m contribute to the coefficient
  of x^m; `expm1Comp` is exactly this. All iterates have zero constant term.
* For fixed n, the coefficient of x^(n+1) in F^{r}(x) is a polynomial in r. As in the PARI
  program of the entry, it is computed as the interpolating polynomial through the points
  (r, [x^(n+1)] F^{r}(x)) for r = 0, 1, ..., 2n+1 (`coeffPoly n`). T(n, k) is the numerator
  (a signed integer, as in the data, e.g. T(2, 2) = -1 for the coefficient -1/12) of the
  coefficient of r^(n+1-k) in it. Although the name says denominators, the data and the PARI
  program give the numerators; A381931 holds the denominators.
* Offsets. Read literally, A064169(n - 1) disagrees with the data for every n >= 2, already at
  n = 2 (|T(2,2)| = 1 but A064169(1) = 0) and n = 3 (|T(3,2)| = 5 but A064169(2) = 1). The data
  match A064169(n) at all listed values (1, 5, 13, 77, 29, 223, 481, 4609, ...), so A064169(n - 1)
  evidently counts terms of A064169 from 0, that is, means the n-th term A064169(n). We state the
  intended reading: for every n >= 2 (rows n >= 2 have a column k = 2),
  abs(T(n, 2)) = A064169(n).
-/

namespace OMA.S_oeis_a381932

open PowerSeries

/-- exp(g) - 1 for a power series g with zero constant term: the coefficient of x^m is
Sum_{j=1..m} [x^m] g^j / j!. -/
noncomputable def expm1Comp (g : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => ∑ j ∈ Finset.Icc 1 m, coeff m (g ^ j) / (j.factorial : ℚ)

/-- The k-fold iterate F^{k} of exp(x) - 1: F^{0}(x) = x, F^{k+1}(x) = exp(F^{k}(x)) - 1. -/
noncomputable def iterExp : ℕ → PowerSeries ℚ
  | 0 => X
  | k + 1 => expm1Comp (iterExp k)

/-- The coefficient of x^(n+1) in F^{r}(x) as a polynomial in r: the interpolating polynomial
through the points (r, [x^(n+1)] F^{r}(x)), r = 0, 1, ..., 2n+1. -/
noncomputable def coeffPoly (n : ℕ) : Polynomial ℚ :=
  Lagrange.interpolate (Finset.range (2 * n + 2)) (fun r : ℕ => (r : ℚ))
    (fun r : ℕ => coeff (n + 1) (iterExp r))

/-- T(n, k): the numerator of the coefficient of r^(n+1-k) in `coeffPoly n`. -/
noncomputable def T (n k : ℕ) : ℤ :=
  ((coeffPoly n).coeff (n + 1 - k)).num

/-- The m-th harmonic number. -/
def harmonicQ (m : ℕ) : ℚ := ∑ i ∈ Finset.Icc 1 m, (1 : ℚ) / i

/-- A064169(m): numerator minus denominator of the m-th harmonic number. -/
def A064169 (m : ℕ) : ℤ := (harmonicQ m).num - (harmonicQ m).den

theorem main : ∀ n : ℕ, 2 ≤ n → |T n 2| = A064169 n := by
  sorry

end OMA.S_oeis_a381932
