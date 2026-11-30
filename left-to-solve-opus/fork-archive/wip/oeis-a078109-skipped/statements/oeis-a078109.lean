import Mathlib

/-!
# A078109: eventual 2-cycle of u(k) = abs(u(k-1)-u(k-2)-u(k-3)) for odd u(3)

Source: https://oeis.org/A078109

Name (from the entry): Let u(1)=u(2)=1, u(3)=2n, u(k) = abs(u(k-1)-u(k-2)-u(k-3)) and
M(k) = Max_{1<=i<=k} u(i), then for any k >= a(n), M(k) = floor(sqrt(k + A078108(n))).

Comment of the entry (Benoit Cloitre):
Conjecture : a(n) always exists, a(n)/n^2 is bounded. If initial conditions are u(1)=u(2)=1,
u(3)=2n+1, then u(k) reaches a 2-cycle for any k>m large enough (cf. A078098)

Formalization notes.
* The comment records separate conjectures. This file formalizes the last one, about the
  odd initial condition u(3) = 2n+1: from some index m on, the sequence u is periodic with
  period exactly 2 (u(k+2) = u(k) and u(k+1) <> u(k) for every k > m). The same 2-cycle
  (v(n), w(n)) is the subject of A078098, whose terms Max(v(n), w(n)) presuppose it.
* `u n k` is u(k) with the OEIS indexing k >= 1: u(1) = u(2) = 1, u(3) = 2n+1 and
  u(k) = abs(u(k-1) - u(k-2) - u(k-3)) for k >= 4, computed in the integers. The value at
  index 0 is an unused placeholder and never enters the statement (k > m >= 0).
* n ranges over n >= 1, the offset of A078109 and A078098. (For n = 0 the sequence is
  constantly 1, a fixed point rather than a 2-cycle.)
-/

namespace OMA.S_oeis_a078109

/-- u(1) = u(2) = 1, u(3) = 2n+1, u(k) = abs(u(k-1) - u(k-2) - u(k-3)) for k >= 4. -/
def u (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2 * (n : ℤ) + 1
  | k + 4 => |u n (k + 3) - u n (k + 2) - u n (k + 1)|

/-- For every n >= 1, u eventually enters a 2-cycle: there is m such that for all k > m,
u(k+2) = u(k) and u(k+1) <> u(k). -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ m : ℕ, ∀ k : ℕ, m < k → u n (k + 2) = u n k ∧ u n (k + 1) ≠ u n k := by
  sorry

end OMA.S_oeis_a078109
