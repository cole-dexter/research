import Mathlib

/-!
# A247489: hypergeometric(P, Q, -k^k/(k-1)^(k-1)) rounded to the nearest integer

Source: https://oeis.org/A247489

Name (from the entry): Square array read by antidiagonals: A(k, n) = hypergeometric(P, Q,
-k^k/(k-1)^(k-1)) rounded to the nearest integer, P = [(j-n)/k, j=0..k-1] and
Q = [(j-n)/(k-1), j=0..k-2], k>=1, n>=0.

Conjecture (from the comment section of the entry):
Conjecture: hypergeometric(P, Q, -k^k/(k-1)^(k-1)) = sum_{j=0.. floor(n/k)}
binomial(n-(k-1)*j, j) for n>=(k-1)^2, P and Q as above. (This means for n>=(k-1)^2 the
representation is exact without rounding.)

Formalization notes.
* hypergeometric(P, Q, z) is the generalized hypergeometric series
  pFq(P; Q; z) = Sum_{m>=0} (Prod_{p in P} (p)_m) / (Prod_{q in Q} (q)_m) * z^m / m!,
  with the rising factorial (a)_m = a*(a+1)*...*(a+m-1) (the function poch below). Here
  P always contains the nonpositive integer -floor(n/k) (the entry j = n mod k), so the
  series terminates: every term with m > floor(n/k) has a zero factor in its numerator.
  It is formalized as the sum hyp over all m >= 0 (a tsum with only finitely many nonzero
  terms). For n >= (k-1)^2 no denominator (q)_m with m <= floor(n/k) vanishes, so in the
  stated range every term is the usual one and no division by zero occurs among the
  nonzero terms (Lean sets x/0 = 0, which only affects terms whose numerator is 0).
* The parameters are real numbers: P = [(j-n)/k : j = 0..k-1], Q = [(j-n)/(k-1) :
  j = 0..k-2] (empty for k = 1), and z = -k^k/(k-1)^(k-1), where for k = 1 the power
  0^0 is 1 (as in the entry, row k = 1 is 2^n), so z = -1.
* The conjecture is stated for all k >= 1 and all n >= (k-1)^2, with floor(n/k) the
  natural-number quotient n / k, and with n - (k-1)*j an exact difference since
  (k-1)*j <= n for j <= n/k.
-/

namespace OMA.S_oeis_a247489

/-- The rising factorial (a)_m = a*(a+1)*...*(a+m-1). -/
def poch (a : ℝ) (m : ℕ) : ℝ := ∏ l ∈ Finset.range m, (a + l)

/-- The m-th term of the generalized hypergeometric series pFq(P; Q; z). -/
noncomputable def hypTerm (P Q : List ℝ) (z : ℝ) (m : ℕ) : ℝ :=
  (P.map (fun p => poch p m)).prod / (Q.map (fun q => poch q m)).prod * z ^ m /
    (Nat.factorial m : ℝ)

/-- The generalized hypergeometric series pFq(P; Q; z) (terminating in this entry). -/
noncomputable def hyp (P Q : List ℝ) (z : ℝ) : ℝ := ∑' m : ℕ, hypTerm P Q z m

/-- P = [(j-n)/k, j=0..k-1]. -/
noncomputable def P (k n : ℕ) : List ℝ :=
  (List.range k).map (fun j : ℕ => ((j : ℝ) - n) / k)

/-- Q = [(j-n)/(k-1), j=0..k-2]. -/
noncomputable def Q (k n : ℕ) : List ℝ :=
  (List.range (k - 1)).map (fun j : ℕ => ((j : ℝ) - n) / ((k : ℝ) - 1))

/-- The argument -k^k/(k-1)^(k-1). -/
noncomputable def z (k : ℕ) : ℝ := -((k : ℝ) ^ k) / ((k : ℝ) - 1) ^ (k - 1)

theorem main : ∀ k n : ℕ, 1 ≤ k → (k - 1) ^ 2 ≤ n →
    hyp (P k n) (Q k n) (z k) =
      ∑ j ∈ Finset.range (n / k + 1), ((Nat.choose (n - (k - 1) * j) j : ℕ) : ℝ) := by
  sorry

end OMA.S_oeis_a247489
