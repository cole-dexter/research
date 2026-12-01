import Mathlib

/-! # Squared charge amplitudes on a qutrit Weyl line

After phase changes the three amplitudes of a singular Weyl-line matrix sum to
zero. Their lengths therefore obey the triangle inequalities. This proves the
quadratic disk constraint used by the rational polygon certificate.
-/
namespace WernerChargeDisk

theorem triangle_disk {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : c ≤ a+b) (hbc : a ≤ b+c) (hca : b ≤ c+a) :
    2*(a^4+b^4+c^4) ≤ (a^2+b^2+c^2)^2 := by
  have h : 0 ≤ (a+b+c)*(a+b-c)*(b+c-a)*(c+a-b) := by
    apply mul_nonneg _ (sub_nonneg.mpr hca)
    apply mul_nonneg _ (sub_nonneg.mpr hbc)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hab)
  nlinarith only [h]

theorem cancel_disk {x y z : ℂ} (h : x + y + z = 0) :
    2*(‖x‖^4+‖y‖^4+‖z‖^4) ≤ (‖x‖^2+‖y‖^2+‖z‖^2)^2 := by
  have hz : z = -(x+y) := by linear_combination h
  have hx : x = -(y+z) := by linear_combination h
  have hy : y = -(z+x) := by linear_combination h
  apply triangle_disk (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  · calc ‖z‖ = ‖x+y‖ := by rw [hz, norm_neg]
         _ ≤ _ := norm_add_le _ _
  · calc ‖x‖ = ‖y+z‖ := by rw [hx, norm_neg]
         _ ≤ _ := norm_add_le _ _
  · calc ‖y‖ = ‖z+x‖ := by rw [hy, norm_neg]
         _ ≤ _ := norm_add_le _ _

#print axioms cancel_disk
end WernerChargeDisk
