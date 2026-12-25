import Mathlib

/-!
# Distance for a quadratic zero splitting into two simple zeros

The local weight is the modulus of z² − t². The weighted length of every C¹
curve dominates the displacement of the cubic primitive. The straight segment
from −t to t attains this bound. This file concerns the local model only.
-/

namespace QuadraticDistance

noncomputable section

open intervalIntegral

def primitive (t z : ℂ) : ℂ := z ^ 3 / 3 - t ^ 2 * z

def length (t : ℂ) (γ : ℝ → ℂ) (a b : ℝ) : ℝ :=
  ∫ x in a..b, ‖(γ x ^ 2 - t ^ 2) * deriv γ x‖

lemma primitive_bound (t : ℂ) {γ : ℝ → ℂ} (hc : ContDiff ℝ 1 γ)
    {a b : ℝ} (hab : a ≤ b) :
    ‖primitive t (γ b) - primitive t (γ a)‖ ≤ length t γ a b := by
  have hd (x : ℝ) (_ : x ∈ Set.uIcc a b) :
      HasDerivAt (fun s ↦ primitive t (γ s)) ((γ x ^ 2 - t ^ 2) * deriv γ x) x := by
    have h := (hc.differentiable one_ne_zero x).hasDerivAt
    have he := ((h.pow 3).div_const 3).sub (h.const_mul (t ^ 2))
    have heq : (γ x ^ 2 - t ^ 2) * deriv γ x =
        (↑(3 : ℕ) * γ x ^ (3 - 1 : ℕ) * deriv γ x) / 3 - t ^ 2 * deriv γ x := by
      norm_num
      ring
    rw [heq]
    exact he
  have hint : IntervalIntegrable (fun x ↦ (γ x ^ 2 - t ^ 2) * deriv γ x) MeasureTheory.volume a b :=
    (((hc.continuous.pow 2).sub continuous_const).mul
      (hc.continuous_deriv le_rfl)).intervalIntegrable _ _
  rw [← integral_eq_sub_of_hasDerivAt hd hint]
  exact norm_integral_le_integral_norm hab

lemma lower_bound (t : ℂ) {γ : ℝ → ℂ} (hc : ContDiff ℝ 1 γ)
    {a b : ℝ} (hab : a ≤ b) (ha : γ a = -t) (hb : γ b = t) :
    4 / 3 * ‖t‖ ^ 3 ≤ length t γ a b := by
  have h := primitive_bound t hc hab
  rw [ha, hb, show primitive t t - primitive t (-t) = -(4 / 3 * t ^ 3) by
    unfold primitive; ring, norm_neg, norm_mul, norm_pow] at h
  simpa using h

lemma segment_length (t : ℂ) : length t (fun x ↦ (x : ℂ) * t) (-1) 1 = 4 / 3 * ‖t‖ ^ 3 := by
  calc
    _ = ∫ x : ℝ in (-1)..1, (1 - x ^ 2) * ‖t‖ ^ 3 := by
      apply integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have hx' : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hd : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * t) t x := by
        simpa using (hasDerivAt_id' x).ofReal_comp.mul_const t
      dsimp only
      rw [hd.deriv, show ((x : ℂ) * t) ^ 2 - t ^ 2 = -((1 - x ^ 2 : ℝ) : ℂ) * t ^ 2 by
        push_cast; ring, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hx', norm_pow]
      ring
    _ = _ := by
      rw [integral_mul_const, integral_sub
        (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ x ^ 2)
        (continuous_const.intervalIntegrable _ _)
        ((show Continuous (fun x : ℝ ↦ x ^ 2) by fun_prop).intervalIntegrable _ _), integral_const, integral_pow]
      norm_num

/-- The exact minimum among C¹ paths, attained along a straight segment. -/
theorem minimum (t : ℂ) :
    IsLeast {a : ℝ | ∃ γ : ℝ → ℂ, ContDiff ℝ 1 γ ∧ γ (-1) = -t ∧ γ 1 = t ∧
      length t γ (-1) 1 = a} (4 / 3 * ‖t‖ ^ 3) := by
  constructor
  · exact ⟨fun x ↦ (x : ℂ) * t, Complex.ofRealCLM.contDiff.mul contDiff_const,
      by simp, by simp, segment_length t⟩
  · rintro a ⟨γ, hc, h₀, h₁, rfl⟩
    exact lower_bound t hc (by norm_num) h₀ h₁

/-- Even the initial portion of a path escaping the disk of radius 3‖t‖
has length at least four times the minimum. -/
theorem exit_bound (t : ℂ) {γ : ℝ → ℂ} (hc : ContDiff ℝ 1 γ)
    {a b : ℝ} (hab : a ≤ b) (ha : γ a = -t) (hb : ‖γ b‖ = 3 * ‖t‖) :
    16 / 3 * ‖t‖ ^ 3 ≤ length t γ a b := by
  have h := norm_sub_norm_le (γ b ^ 3 / 3) (t ^ 2 * γ b)
  change _ ≤ ‖primitive t (γ b)‖ at h
  rw [norm_div, norm_mul, norm_pow, norm_pow, hb] at h
  have h₃ : ‖(3 : ℂ)‖ = 3 := by norm_num
  rw [h₃] at h
  have hstart : ‖primitive t (γ a)‖ = 2 / 3 * ‖t‖ ^ 3 := by
    rw [ha, show primitive t (-t) = 2 / 3 * t ^ 3 by unfold primitive; ring, norm_mul,
      norm_pow]
    norm_num
  apply le_trans _ (primitive_bound t hc hab)
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [hstart]
  linarith

end

end QuadraticDistance
