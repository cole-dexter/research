/-
Blueprint D3 (paper eq. (14)): the `L`-periodisation of the line kernel `k` is the circular
kernel `h_L(t) = (π/L) csc (π t / L)`.
-/
import Chenciner.Period.IntegralCsc

open MeasureTheory Set Filter Topology

namespace Chenciner.Period

/-- **D3.** Eq. (14): the `L`-periodisation of `k` is the circular kernel. -/
theorem hasSum_kK_period {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (htL : t < L) :
    HasSum (fun m : ℕ => kK L (t + m * L) + kK L (((m : ℝ) + 1) * L - t)) (hper L t) := by
  have hLt : 0 < L - t := by linarith
  have hm := (continuous_wL L).aestronglyMeasurable (μ := volume.restrict (Ioi (0 : ℝ)))
  have h1 := hasSum_laplace_shift (ψ := wL L) hL ht hm (abs_wL_le hL)
  have h2 := hasSum_laplace_shift (ψ := wL L) hL hLt hm (abs_wL_le hL)
  have hcongr : ∀ {a : ℝ}, 0 < a →
      (∫ s in Ioi (0 : ℝ), wL L s * Real.exp (-(s * a)) / (1 - Real.exp (-(L * s))))
        = ∫ s in Ioi (0 : ℝ), Real.exp (-(s * a)) / (1 + Real.exp (-(L * s))) := by
    intro a _
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have := wL_div hL hs
    rw [mul_div_right_comm, this]
    ring
  have hint : ∀ {a : ℝ}, 0 < a →
      IntegrableOn (fun s : ℝ => Real.exp (-(s * a)) / (1 + Real.exp (-(L * s)))) (Ioi 0) := by
    intro a ha
    refine Integrable.mono' (integrableOn_exp_neg_mul ha) (Continuous.aestronglyMeasurable ?_) ?_
    · refine Continuous.div (by fun_prop) (by fun_prop) ?_
      intro s; have := Real.exp_pos (-(L * s)); linarith
    · refine Eventually.of_forall fun s => ?_
      have hq := Real.exp_pos (-(L * s))
      have hE := Real.exp_pos (-(s * a))
      rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
      nlinarith
  have h := h1.add h2
  rw [hcongr ht, hcongr hLt, ← integral_add (hint ht) (hint hLt)] at h
  have e : (fun s : ℝ => Real.exp (-(s * t)) / (1 + Real.exp (-(L * s)))
        + Real.exp (-(s * (L - t))) / (1 + Real.exp (-(L * s))))
      = fun s => (Real.exp (-(s * t)) + Real.exp (-(s * (L - t)))) / (1 + Real.exp (-(L * s))) := by
    funext s; ring
  rw [e, integral_csc hL ht htL] at h
  refine h.congr_fun ?_
  intro m
  unfold kK
  congr 2; ring

end Chenciner.Period
