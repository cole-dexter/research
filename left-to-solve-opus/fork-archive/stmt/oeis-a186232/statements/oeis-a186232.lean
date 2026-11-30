import Mathlib

/-!
# A186232: Row sums of A185249.

Source: https://oeis.org/A186232

Conjecture (comment section of the entry, from Vaclav Kotesovec, Aug 27 2023):
a(n)^(1/n^2) tends to 1.1130228... (based on the first 750 terms).
Conjecture: the constant is the same as in A343032.

Formalization notes.
* A185249 (offset 0) is the triangle T(n,k), n >= 0, 0 <= k <= n, given in the formula
  section of that entry (Petros Hadjicostas, Sep 04 2019; it matches all of its data):
  T(n,k) = Product_{1 <= i <= j <= k} (n-k+i+j)/(i+j) if n - k is even, and 0 otherwise.
  An empty product (k = 0) is 1. This is `T` below; its values are computed in the reals
  (they are integers). A186232 (offset 0) is the row sum a(n) = Sum_{k=0..n} T(n,k), the
  function `a`; data 1, 1, 2, 3, 7, 18, 58, 221, 1055, ...
* A343032 (offset 0) is the row sum of A073165, given in its formula section by
  a(n) = Sum_{k=0..n} Product_{1 <= i <= j <= k} (n-k+i+j-1)/(i+j-1); this is the function
  `b`, data 1, 2, 4, 9, 24, 78, 313, 1557, ... In both products i >= 1, so the denominators
  i + j and i + j - 1 are positive, and n - k is a natural number because k <= n.
* The constant of A343032 is Limit_{n -> infinity} A343032(n)^(1/n^2) (stated in that entry
  as 1.1130228557...). The conjecture says that a(n)^(1/n^2) tends to a limit and that this
  limit is the same constant. It is stated as: there is a real L such that both
  a(n)^(1/n^2) and A343032(n)^(1/n^2) tend to L (the existence of the limits is part of the
  claim, as in the entries). Powers are real powers x ^ (1 / n^2); at n = 0 the exponent is
  0, which does not affect the limits.
-/

namespace OMA.S_oeis_a186232

open Filter Topology

/-- A185249: T(n,k) = Product_{1 <= i <= j <= k} (n-k+i+j)/(i+j) if n - k is even, else 0. -/
noncomputable def T (n k : ℕ) : ℝ :=
  if (n - k) % 2 = 0 then
    ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc i k,
      (((n - k : ℕ) : ℝ) + i + j) / ((i : ℝ) + j)
  else 0

/-- A186232: a(n) = Sum_{k=0..n} T(n,k). -/
noncomputable def a (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 1), T n k

/-- A343032: b(n) = Sum_{k=0..n} Product_{1 <= i <= j <= k} (n-k+i+j-1)/(i+j-1). -/
noncomputable def b (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc i k,
    (((n - k : ℕ) : ℝ) + i + j - 1) / ((i : ℝ) + j - 1)

/-- a(n)^(1/n^2) and A343032(n)^(1/n^2) converge to the same constant. -/
theorem main : ∃ L : ℝ,
    Tendsto (fun n : ℕ => a n ^ ((1 : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 L) ∧
    Tendsto (fun n : ℕ => b n ^ ((1 : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 L) := by
  sorry

end OMA.S_oeis_a186232
