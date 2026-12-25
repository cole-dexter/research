import Mathlib

/-!
# A244009: Decimal expansion of 1 - log(2).

Source: https://oeis.org/A244009

Conjecture (from the formula section of the entry, Peter Bala, Mar 04 2024):
Equals 1/(4 - 4/(7 - 12/(10 - ... - 2*n*(n-1)/((3*n+1) - ...)))) (an equivalent continued
fraction for 1 - log(2) was conjectured by the Ramanujan machine).

Formalization notes.
* The continued fraction has partial denominators 3n+1 at level n >= 1 (4, 7, 10, ...) and
  the partial numerator 2n(n-1) in front of level n >= 2 (4, 12, 24, ...).
* `tail k n` is the finite tail starting at level n and stopping at level n + k:
  tail 0 n = 3n+1 and tail (k+1) n = (3n+1) - 2(n+1)n / tail k (n+1).
  So `conv N = 1 / tail N 1` = 1/(4 - 4/(7 - ... - 2(N+1)N/(3(N+1)+1))) is the truncation
  of the continued fraction after level N + 1 (conv 0 = 1/4, conv 1 = 7/24, ...).
* The value of the infinite continued fraction is the limit of its truncations, so the
  claim is that conv N tends to 1 - log 2 (log is the natural logarithm).
-/

namespace OMA.S_oeis_a244009

open Filter Topology

/-- `tail k n` = (3n+1) - 2(n+1)n/((3(n+1)+1) - ... - 2(n+k)(n+k-1)/(3(n+k)+1)). -/
noncomputable def tail : ℕ → ℕ → ℝ
  | 0, n => 3 * (n : ℝ) + 1
  | k + 1, n => (3 * (n : ℝ) + 1) - 2 * ((n : ℝ) + 1) * n / tail k (n + 1)

/-- The truncation 1/(4 - 4/(7 - 12/(10 - ... - 2(N+1)N/(3(N+1)+1)))). -/
noncomputable def conv (N : ℕ) : ℝ := 1 / tail N 1

theorem main : Tendsto conv atTop (𝓝 (1 - Real.log 2)) := by
  sorry

end OMA.S_oeis_a244009
