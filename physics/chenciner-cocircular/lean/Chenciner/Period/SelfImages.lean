/-
Blueprint D5 (paper eq. (15)): `∑_{m ≥ 1} k(mL) = log 2 / L`.
-/
import Chenciner.Period.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open MeasureTheory Set Filter Topology

namespace Chenciner.Period

/-- `∫_0^∞ e^{-Ls} / (1 + e^{-Ls}) ds = log 2 / L`. -/
theorem integral_exp_div_one_add_exp {L : ℝ} (hL : 0 < L) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-(L * s)) / (1 + Real.exp (-(L * s))) = Real.log 2 / L := by
  have hL' : L ≠ 0 := hL.ne'
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt
      (fun s : ℝ => -(1 / L) * Real.log (1 + Real.exp (-(L * s))))
      (Real.exp (-(L * s)) / (1 + Real.exp (-(L * s)))) s := by
    intro s _
    have hq := Real.exp_pos (-(L * s))
    have h1 : HasDerivAt (fun s : ℝ => -(L * s)) (-L) s := by
      have h := (hasDerivAt_id' s).const_mul (-L)
      rw [mul_one] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp)
    have h2 := (h1.exp.const_add 1).log (by linarith)
    have h3 := h2.const_mul (-(1 / L))
    have e : -(1 / L) * (Real.exp (-(L * s)) * -L / (1 + Real.exp (-(L * s))))
        = Real.exp (-(L * s)) / (1 + Real.exp (-(L * s))) := by
      have : 1 + Real.exp (-(L * s)) ≠ 0 := by linarith
      field_simp
    rw [e] at h3
    exact h3
  have hint : IntegrableOn (fun s : ℝ => Real.exp (-(L * s)) / (1 + Real.exp (-(L * s))))
      (Ioi 0) := by
    have h := integrableOn_exp_mul_Ioi (a := -L) (by linarith) 0
    refine Integrable.mono' h (Continuous.aestronglyMeasurable ?_) ?_
    · refine Continuous.div (by fun_prop) (by fun_prop) ?_
      intro s; have := Real.exp_pos (-(L * s)); linarith
    · refine Eventually.of_forall fun s => ?_
      have hq := Real.exp_pos (-(L * s))
      rw [Real.norm_of_nonneg (by positivity), neg_mul, div_le_iff₀ (by linarith)]
      nlinarith
  have hlim : Tendsto (fun s : ℝ => -(1 / L) * Real.log (1 + Real.exp (-(L * s)))) atTop
      (𝓝 (-(1 / L) * Real.log (1 + 0))) := by
    have h1 : Tendsto (fun s : ℝ => -(L * s)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hL)
    have h2 : Tendsto (fun s : ℝ => Real.exp (-(L * s))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    have h3 := (tendsto_const_nhds (x := (1 : ℝ))).add h2
    exact ((Real.continuousAt_log (by norm_num)).tendsto.comp h3).const_mul _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  simp
  norm_num
  field_simp

/-- **D5.** Eq. (15): `2 ∑_{m ≥ 1} k(mL) = 2 log 2 / L`. -/
theorem hasSum_kK_self {L : ℝ} (hL : 0 < L) :
    HasSum (fun m : ℕ => kK L (((m : ℝ) + 1) * L)) (Sself L / 2) := by
  have h := hasSum_laplace_shift (ψ := wL L) hL hL (continuous_wL L).aestronglyMeasurable
    (abs_wL_le hL)
  have e : (∫ s in Ioi (0 : ℝ), wL L s * Real.exp (-(s * L)) / (1 - Real.exp (-(L * s))))
      = Sself L / 2 := by
    rw [show Sself L / 2 = Real.log 2 / L by unfold Sself; ring, ← integral_exp_div_one_add_exp hL]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have := wL_div hL hs
    rw [mul_div_right_comm, this, mul_comm s L]
    ring
  rw [e] at h
  refine h.congr_fun ?_
  intro m
  unfold kK
  congr 1; ring

end Chenciner.Period
