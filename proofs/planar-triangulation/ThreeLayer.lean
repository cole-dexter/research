/-
Authors: Cole Dexter and GPT 6.2 Astra (Codex).
Source problem: https://arxiv.org/abs/1812.04117, Conjecture 1.
Verification and scope: see the README in this directory.
-/
import Mathlib

namespace ThreeLayer

/-- Scalar bound for a cyclic triple of costs ordered with a smallest cost first.
The conditions on the doubled occupancies are exactly the three triangular-number bounds. -/
theorem minimum_first (a x y n₀ n₁ n₂ : ℤ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₀ : 2*n₀ ≤ a*(a-1)) (h₁ : 2*n₁ ≤ (a+x)*(a+x-1))
    (h₂ : 2*n₂ ≤ (a+y)*(a+y-1))
    (h₂₀ : n₂ ≤ n₀ + a) (h₀₁ : n₀ ≤ n₁ + (a+x)) (h₁₂ : n₁ ≤ n₂ + (a+y)) :
    6*(n₀+n₁+n₂) ≤ (3*a+x+y)^2-3*(3*a+x+y)+6 := by
  by_cases large : 9 ≤ x+y
  · nlinarith [mul_nonneg ha (show 0 ≤ x+y-3 by omega),
      mul_nonneg (show 0 ≤ x+y by omega) (show 0 ≤ x+y-9 by omega)]
  · have xsmall : x ≤ 8 := by omega
    have ysmall : y ≤ 8 := by omega
    interval_cases x <;> interval_cases y <;> nlinarith

/-- The cyclic estimate is invariant under choice of the initial layer. -/
theorem cyclic (m₀ m₁ m₂ n₀ n₁ n₂ : ℤ)
    (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (h₀ : 2*n₀ ≤ m₀*(m₀-1)) (h₁ : 2*n₁ ≤ m₁*(m₁-1)) (h₂ : 2*n₂ ≤ m₂*(m₂-1))
    (h₂₀ : n₂ ≤ n₀ + m₀) (h₀₁ : n₀ ≤ n₁ + m₁) (h₁₂ : n₁ ≤ n₂ + m₂) :
    6*(n₀+n₁+n₂) ≤ (m₀+m₁+m₂)^2-3*(m₀+m₁+m₂)+6 := by
  by_cases ha : m₀ ≤ m₁ ∧ m₀ ≤ m₂
  · obtain ⟨h01, h02⟩ := ha
    have h := minimum_first m₀ (m₁-m₀) (m₂-m₀) n₀ n₁ n₂ hm₀ (by omega) (by omega)
      h₀ (by simpa using h₁) (by simpa using h₂) h₂₀ (by simpa using h₀₁) (by simpa using h₁₂)
    convert h using 1
    ring
  by_cases hb : m₁ ≤ m₂
  · have h := minimum_first m₁ (m₂-m₁) (m₀-m₁) n₁ n₂ n₀ hm₁ (by omega) (by omega)
      h₁ (by simpa using h₂) (by simpa using h₀) h₀₁ (by simpa using h₁₂) (by simpa using h₂₀)
    convert h using 1 <;> ring
  · have h := minimum_first m₂ (m₀-m₂) (m₁-m₂) n₂ n₀ n₁ hm₂ (by omega) (by omega)
      h₂ (by simpa using h₀) (by simpa using h₁) h₁₂ (by simpa using h₂₀) (by simpa using h₀₁)
    convert h using 1 <;> ring

#print axioms cyclic
end ThreeLayer
