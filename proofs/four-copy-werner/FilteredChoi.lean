import Mathlib

/-! # The scalar inequality for the cyclic qutrit Choi witness

The residual certificate uses the Choi witness after projecting each laboratory
onto one logical qutrit. Weighted Cauchy–Schwarz reduces its product test to
`cyclic_fraction_bound`. Zero entries follow by continuity of the original
polynomial product test. The finite Weyl-orbit calculation has a separate replay.
-/

namespace WernerFilteredChoi

private theorem cyclic_of_le {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ a^2*c + b^2*a + c^2*b - 3*a*b*c := by
  have decomposition : a^2*c + b^2*a + c^2*b - 3*a*b*c =
      (a/2)*((b-a)^2 + (c-a)^2 + (b-c)^2) + (b-a)*(c-a)^2 := by ring
  rw [decomposition]
  have hdiff := sub_nonneg.mpr hab
  positivity

theorem cyclic_cubic {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3*a*b*c ≤ a^2*c + b^2*a + c^2*b := by
  by_cases hab : a ≤ b
  · linarith only [cyclic_of_le (c := c) ha hab]
  by_cases hbc : b ≤ c
  · linarith only [cyclic_of_le (c := a) hb hbc]
  have hca : c ≤ a := by linarith
  linarith only [cyclic_of_le (c := b) hc hca]

theorem cyclic_fraction_bound {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a/(2*a+b) + b/(2*b+c) + c/(2*c+a) ≤ 1 := by
  have hab : 0 < 2*a+b := by positivity
  have hbc : 0 < 2*b+c := by positivity
  have hca : 0 < 2*c+a := by positivity
  field_simp
  nlinarith only [cyclic_cubic ha.le hb.le hc.le]

#print axioms cyclic_fraction_bound
end WernerFilteredChoi
