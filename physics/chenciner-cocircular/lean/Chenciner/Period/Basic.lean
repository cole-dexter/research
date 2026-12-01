/-
Blueprint §D, common tools for the periodisation: an integrable majorant on `(0, ∞)`, the
exponential form of the weight `w = tanh (L s / 2)`, and the summation of the `L`-translates of a
Laplace transform by dominated convergence (`hasSum_laplace_shift`).
-/
import Chenciner.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Set Filter Topology

namespace Chenciner.Period

/-- The majorant `(1 + s) e^{-sa}` is integrable on `(0, ∞)`. -/
theorem integrableOn_one_add_mul_exp {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => (1 + s) * Real.exp (-(s * a))) (Ioi 0) := by
  have h1 : IntegrableOn (fun s : ℝ => (1 + 2 / a) * Real.exp (-(a / 2) * s)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  refine Integrable.mono' h1 (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
  have hs : 0 < s := hs
  rw [Real.norm_of_nonneg (by positivity)]
  have hE : 0 < Real.exp (-(a / 2) * s) := Real.exp_pos _
  have e : Real.exp (-(s * a)) = Real.exp (-(a / 2) * s) * Real.exp (-(a / 2) * s) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : s * Real.exp (-(a / 2) * s) ≤ 2 / a := by
    have h := Real.add_one_le_exp (s * a / 2)
    have e2 : Real.exp (-(a / 2) * s) = (Real.exp (s * a / 2))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [e2, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) ha]
    nlinarith
  have h3 : Real.exp (-(a / 2) * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h4 : 0 < 2 / a := by positivity
  rw [e]
  nlinarith [mul_nonneg hE.le (sub_nonneg.2 h3), mul_nonneg hE.le (sub_nonneg.2 h2)]

/-- Integrability on `(0, ∞)` by comparison with `C (1 + s) e^{-sa}`. -/
theorem integrableOn_of_bound {g : ℝ → ℝ} {a C : ℝ} (ha : 0 < a)
    (hm : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hb : ∀ s, 0 < s → |g s| ≤ C * ((1 + s) * Real.exp (-(s * a)))) :
    IntegrableOn g (Ioi 0) :=
  Integrable.mono' ((integrableOn_one_add_mul_exp ha).const_mul C) hm
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => hb s hs))

/-- `tanh (L s / 2) = (1 - e^{-Ls}) / (1 + e^{-Ls})`. -/
theorem wL_eq (L s : ℝ) :
    wL L s = (1 - Real.exp (-(L * s))) / (1 + Real.exp (-(L * s))) := by
  unfold wL
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h : Real.exp (L * s / 2) * Real.exp (-(L * s / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have e : Real.exp (-(L * s)) = Real.exp (-(L * s / 2)) * Real.exp (-(L * s / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have hpos := Real.exp_pos (L * s / 2)
  have hpos' := Real.exp_pos (-(L * s / 2))
  rw [e, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination Real.exp (-(L * s / 2)) * h

theorem continuous_wL (L : ℝ) : Continuous (wL L) := by
  unfold wL
  have : (fun s : ℝ => Real.tanh (L * s / 2))
      = fun s => Real.sinh (L * s / 2) / Real.cosh (L * s / 2) := by
    funext s; rw [Real.tanh_eq_sinh_div_cosh]
  rw [this]
  exact Continuous.div (by fun_prop) (by fun_prop) (fun s => (Real.cosh_pos _).ne')

theorem exp_neg_lt_one {L s : ℝ} (hL : 0 < L) (hs : 0 < s) : Real.exp (-(L * s)) < 1 :=
  by
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.2 (by nlinarith [mul_pos hL hs])

/-- `0 ≤ w(s) ≤ 1 - e^{-Ls}` and `w(s) / (1 - e^{-Ls}) = 1 / (1 + e^{-Ls})` for `s > 0`. -/
theorem wL_nonneg {L s : ℝ} (hL : 0 < L) (hs : 0 < s) : 0 ≤ wL L s := by
  rw [wL_eq]
  have := exp_neg_lt_one hL hs
  have := Real.exp_pos (-(L * s))
  exact div_nonneg (by linarith) (by linarith)

theorem wL_le {L s : ℝ} (hL : 0 < L) (hs : 0 < s) : wL L s ≤ 1 - Real.exp (-(L * s)) := by
  rw [wL_eq]
  have := exp_neg_lt_one hL hs
  have hq := Real.exp_pos (-(L * s))
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem wL_div {L s : ℝ} (hL : 0 < L) (hs : 0 < s) :
    wL L s / (1 - Real.exp (-(L * s))) = 1 / (1 + Real.exp (-(L * s))) := by
  rw [wL_eq]
  have := exp_neg_lt_one hL hs
  have hq := Real.exp_pos (-(L * s))
  have h1 : 1 - Real.exp (-(L * s)) ≠ 0 := by linarith
  have h2 : 1 + Real.exp (-(L * s)) ≠ 0 := by linarith
  field_simp

/-- **Summation of the `L`-translates of a Laplace transform** (dominated convergence for the
geometric series `∑ e^{-mLs}`; all terms are dominated by `(1 + s) e^{-sa}`). -/
theorem hasSum_laplace_shift {ψ : ℝ → ℝ} {L a : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hmeas : AEStronglyMeasurable ψ (volume.restrict (Ioi 0)))
    (hb : ∀ s, 0 < s → |ψ s| ≤ (1 + s) * (1 - Real.exp (-(L * s)))) :
    HasSum (fun m : ℕ => laplace ψ (a + m * L))
      (∫ s in Ioi (0 : ℝ), ψ s * Real.exp (-(s * a)) / (1 - Real.exp (-(L * s)))) := by
  unfold laplace
  have hexp : ∀ (s : ℝ) (m : ℕ), Real.exp (-(s * (a + m * L)))
      = Real.exp (-(s * a)) * Real.exp (-(L * s)) ^ m := by
    intro s m
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  refine hasSum_integral_of_dominated_convergence
    (fun m s => (1 + s) * (1 - Real.exp (-(L * s))) * Real.exp (-(s * a))
      * Real.exp (-(L * s)) ^ m) ?_ ?_ ?_ ?_ ?_
  · intro m
    exact hmeas.mul (Continuous.aestronglyMeasurable (by fun_prop))
  · intro m
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hexp]
    have h := mul_le_mul_of_nonneg_right (hb s hs)
      (show 0 ≤ Real.exp (-(s * a)) * Real.exp (-(L * s)) ^ m by positivity)
    exact le_of_le_of_eq h (by ring)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le (exp_neg_lt_one hL hs)).mul_left _
  · refine (integrableOn_one_add_mul_exp ha).congr_fun ?_ measurableSet_Ioi
    intro s hs
    have hq := exp_neg_lt_one hL hs
    have h1 : 1 - Real.exp (-(L * s)) ≠ 0 := by linarith
    simp only
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hq]
    have aux : ∀ c e q : ℝ, 1 - q ≠ 0 → c * e = c * (1 - q) * e * (1 - q)⁻¹ := by
      intro c e q h; field_simp
    exact aux _ _ _ h1
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    have hq := exp_neg_lt_one hL hs
    have h := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left
      (ψ s * Real.exp (-(s * a)))
    rw [← div_eq_mul_inv] at h
    refine h.congr_fun ?_
    intro m; rw [hexp, mul_assoc]

/-- The weight satisfies the hypothesis of `hasSum_laplace_shift`. -/
theorem abs_wL_le {L : ℝ} (hL : 0 < L) (s : ℝ) (hs : 0 < s) :
    |wL L s| ≤ (1 + s) * (1 - Real.exp (-(L * s))) := by
  rw [abs_of_nonneg (wL_nonneg hL hs)]
  have := wL_le hL hs
  have := exp_neg_lt_one hL hs
  nlinarith

theorem abs_mul_wL_le {L : ℝ} (hL : 0 < L) (s : ℝ) (hs : 0 < s) :
    |s * wL L s| ≤ (1 + s) * (1 - Real.exp (-(L * s))) := by
  rw [abs_of_nonneg (mul_nonneg hs.le (wL_nonneg hL hs))]
  have := wL_le hL hs
  have := exp_neg_lt_one hL hs
  have := wL_nonneg hL hs
  nlinarith

end Chenciner.Period
