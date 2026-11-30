import Mathlib

/-!
# A123725: numerators of partial quotients of a continued fraction for Sum x^(2^n-1)/(n+1)^s

Source: https://oeis.org/A123725

Name (from the entry): Numerators of fractional partial quotients appearing in a continued
fraction for the power series Sum_{n>=0} x^(2^n - 1)/(n+1)^s.

From the example section of the entry (Paul D. Hanna):
Z(x,s) = Sum_{n>=0} x^(2^n-1)/(n+1)^s = 1 + x/2^s + x^3/3^s + x^7/4^s + ...
may be expressed by the continued fraction
Z(x,s) = [1; f(1)^s/x, -f(2)^s/x, -f(3)^s/x, ..., f(n)^s*(-1)^e(n)/x, ...]
such that the (2^n-1)-th convergent = Sum_{k=0..n} x^(2^k-1)/(k+1)^s,
where f(n) = (b(n)+2)/(b(n)+1)^2 and e(n) = A073089(n+1) for n>=1,
and b(n) = A007814(n) the exponent of highest power of 2 dividing n.
The cases s = 1, 2, 3 are worked out, and the entry concludes:
Conjecture: It is conjectured that these patterns continue for all s.

Formalization notes.
* s and x are real numbers with x <> 0; (n+1)^s and f(n)^s are real powers of positive
  reals (Real.rpow), so every real s is covered, in particular s = 1, 2, 3, ...
* [b0; b1, b2, ...] is the continued fraction b0 + 1/(b1 + 1/(b2 + ...)) with the partial
  quotients `pq s x n`: b0 = 1 and b(n) = f(n)^s * (-1)^e(n) / x for n >= 1. Its k-th
  convergent [b0; b1, ..., bk] is p(k+1)/q(k+1) with the usual recurrences
  p(k+2) = b(k+1) p(k+1) + p(k), q(k+2) = b(k+1) q(k+1) + q(k), p(0) = 1, p(1) = b0,
  q(0) = 0, q(1) = 1 (so p(k+1), q(k+1) are the classical p_k, q_k).
* The pattern is the identity between the (2^n-1)-th convergent and the n-th partial sum,
  for every n >= 0 (for n = 0 it reads 1 = 1). This identity for all n is what determines
  the continued fraction expansion of Z(x,s) given in the entry.
* A007814(n) is `padicValNat 2 n`. A073089 is defined by the recurrence stated in its entry:
  a(1) = a(4n+2) = a(8n+7) = a(16n+13) = 0, a(4n) = a(8n+3) = a(16n+5) = 1,
  a(8n+1) = a(4n+1) (offset 1; the value at 0 is irrelevant here).
-/

namespace OMA.S_oeis_a123725

/-- A073089, via the recurrence from its entry: a(1) = a(4n+2) = a(8n+7) = a(16n+13) = 0,
a(4n) = a(8n+3) = a(16n+5) = 1, a(8n+1) = a(4n+1). (The value at 0 is a placeholder.) -/
def A073089 (n : ℕ) : ℕ :=
  if h1 : n ≤ 1 then 0
  else if h2 : n % 4 = 2 ∨ n % 8 = 7 ∨ n % 16 = 13 then 0
  else if h3 : n % 4 = 0 ∨ n % 8 = 3 ∨ n % 16 = 5 then 1
  else A073089 (n / 2 + 1)
decreasing_by omega

/-- A007814: the exponent of the highest power of 2 dividing n. -/
def A007814 (n : ℕ) : ℕ := padicValNat 2 n

/-- The partial quotients: 1 for n = 0, and f(n)^s * (-1)^e(n) / x for n >= 1, where
f(n) = (b(n)+2)/(b(n)+1)^2, b = A007814 and e(n) = A073089(n+1). -/
noncomputable def pq (s x : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else
    (((A007814 n : ℝ) + 2) / ((A007814 n : ℝ) + 1) ^ 2) ^ s * (-1) ^ A073089 (n + 1) / x

/-- Numerators: `p s x (k + 1)` is the numerator of the k-th convergent, `p s x 0 = 1`. -/
noncomputable def p (s x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => pq s x 0
  | k + 2 => pq s x (k + 1) * p s x (k + 1) + p s x k

/-- Denominators: `q s x (k + 1)` is the denominator of the k-th convergent, `q s x 0 = 0`. -/
noncomputable def q (s x : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => pq s x (k + 1) * q s x (k + 1) + q s x k

/-- The k-th convergent [b0; b1, ..., bk] of the continued fraction with partial quotients
`pq s x`. -/
noncomputable def convergent (s x : ℝ) (k : ℕ) : ℝ := p s x (k + 1) / q s x (k + 1)

theorem main : ∀ s x : ℝ, x ≠ 0 → ∀ n : ℕ,
    convergent s x (2 ^ n - 1) =
      ∑ k ∈ Finset.range (n + 1), x ^ (2 ^ k - 1) / ((k : ℝ) + 1) ^ s := by
  sorry

end OMA.S_oeis_a123725
