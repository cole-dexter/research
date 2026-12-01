/-
Blueprint D4: the differentiated periodisation
`∑_{m ≥ 0} [U(t + mL) - U((m+1)L - t)] = -h_L'(t) = (π/L)² cos(π t/L) / sin²(π t/L)`.
The series is summed by dominated convergence (`hasSum_laplace_shift`); the resulting integral is
`-(d/dt)` of the integral of D2, by differentiation under the integral sign.
-/
import Chenciner.Period.IntegralCsc
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open MeasureTheory Set Filter Topology

namespace Chenciner.Period

/-- `h_L' = -hperD`. -/
theorem hasDerivAt_hper {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (htL : t < L) :
    HasDerivAt (hper L) (-hperD L t) t := by
  have hsin : Real.sin (Real.pi * t / L) ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ hL]
    exact mul_lt_mul_of_pos_left htL Real.pi_pos
  have h1 : HasDerivAt (fun τ : ℝ => Real.pi * τ / L) (Real.pi * 1 / L) t :=
    ((hasDerivAt_id' t).const_mul Real.pi).div_const L
  have h2 := (hasDerivAt_const t (Real.pi / L)).div h1.sin hsin
  have e : (0 * Real.sin (Real.pi * t / L)
        - Real.pi / L * (Real.cos (Real.pi * t / L) * (Real.pi * 1 / L)))
        / Real.sin (Real.pi * t / L) ^ 2 = -hperD L t := by
    unfold hperD
    field_simp
    ring
  rw [e] at h2
  exact h2

/-- The integral of D2, differentiated in `t` under the integral sign. -/
theorem integral_deriv_csc {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (htL : t < L) :
    ∫ s in Ioi (0 : ℝ), (Real.exp (-(s * t)) * -s + Real.exp (-(s * (L - t))) * s)
        / (1 + Real.exp (-(L * s))) = -hperD L t := by
  set δ : ℝ := min t (L - t) / 2 with hδ
  have hδpos : 0 < δ := by
    have : 0 < min t (L - t) := lt_min ht (by linarith)
    positivity
  have hδt : 2 * δ ≤ t := by rw [hδ]; linarith [min_le_left t (L - t)]
  have hδL : 2 * δ ≤ L - t := by rw [hδ]; linarith [min_le_right t (L - t)]
  have hne : ∀ s : ℝ, 1 + Real.exp (-(L * s)) ≠ 0 := by
    intro s; have := Real.exp_pos (-(L * s)); linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (x₀ := t) (s := Metric.ball t δ)
    (F := fun τ s => (Real.exp (-(s * τ)) + Real.exp (-(s * (L - τ)))) / (1 + Real.exp (-(L * s))))
    (F' := fun τ s => (Real.exp (-(s * τ)) * -s + Real.exp (-(s * (L - τ))) * s)
      / (1 + Real.exp (-(L * s))))
    (bound := fun s => 2 * ((1 + s) * Real.exp (-(s * δ))))
    (Metric.ball_mem_nhds t hδpos)
    (Eventually.of_forall fun τ => Continuous.aestronglyMeasurable
      (Continuous.div (by fun_prop) (by fun_prop) hne))
    ?_
    (Continuous.aestronglyMeasurable (Continuous.div (by fun_prop) (by fun_prop) hne))
    ?_ ((integrableOn_one_add_mul_exp hδpos).const_mul 2) ?_
  · have hJ : (fun τ : ℝ => ∫ s in Ioi (0 : ℝ),
          (Real.exp (-(s * τ)) + Real.exp (-(s * (L - τ)))) / (1 + Real.exp (-(L * s))))
        =ᶠ[𝓝 t] hper L := by
      filter_upwards [Ioo_mem_nhds ht htL] with τ hτ
      exact integral_csc hL hτ.1 hτ.2
    exact (hJ.symm.hasDerivAt_iff.2 key.2).unique (hasDerivAt_hper hL ht htL)
  · -- integrability at `t`
    refine integrableOn_of_bound (C := 2) hδpos (Continuous.aestronglyMeasurable
      (Continuous.div (by fun_prop) (by fun_prop) hne)) ?_
    intro s hs
    have hq := Real.exp_pos (-(L * s))
    have h1 : Real.exp (-(s * t)) ≤ Real.exp (-(s * δ)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 : Real.exp (-(s * (L - t))) ≤ Real.exp (-(s * δ)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hE := Real.exp_pos (-(s * δ))
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
    have h3 : Real.exp (-(s * t)) + Real.exp (-(s * (L - t))) ≤ 2 * Real.exp (-(s * δ)) := by
      linarith
    nlinarith [mul_pos hs hE, mul_pos hE hq, mul_pos (mul_pos hs hE) hq]
  · -- the bound
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs τ hτ => ?_)
    have hs : 0 < s := hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    have hq := Real.exp_pos (-(L * s))
    have h1 : Real.exp (-(s * τ)) ≤ Real.exp (-(s * δ)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 : Real.exp (-(s * (L - τ))) ≤ Real.exp (-(s * δ)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hE := Real.exp_pos (-(s * δ))
    have hE1 := Real.exp_pos (-(s * τ))
    have hE2 := Real.exp_pos (-(s * (L - τ)))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < 1 + Real.exp (-(L * s)) by linarith),
      div_le_iff₀ (by linarith)]
    have habs : |Real.exp (-(s * τ)) * -s + Real.exp (-(s * (L - τ))) * s|
        ≤ 2 * (s * Real.exp (-(s * δ))) := by
      rw [abs_le]
      constructor <;> nlinarith [mul_pos hs hE1, mul_pos hs hE2,
        mul_le_mul_of_nonneg_left h1 hs.le, mul_le_mul_of_nonneg_left h2 hs.le]
    nlinarith [mul_pos hs hE, mul_pos hE hq, mul_pos (mul_pos hs hE) hq]
  · -- the pointwise derivative
    refine Eventually.of_forall fun s τ _ => ?_
    have h1 : HasDerivAt (fun τ : ℝ => -(s * τ)) (-s) τ := by
      have h := (hasDerivAt_id' τ).const_mul (-s)
      rw [mul_one] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp)
    have h2 : HasDerivAt (fun τ : ℝ => -(s * (L - τ))) s τ := by
      have h := ((hasDerivAt_id' τ).const_mul s).add_const (-(s * L))
      rw [mul_one] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => by ring)
    exact (h1.exp.add h2.exp).div_const _

/-- **D4.** The differentiated periodisation. -/
theorem hasSum_UK_period {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (htL : t < L) :
    HasSum (fun m : ℕ => UK L (t + m * L) - UK L (((m : ℝ) + 1) * L - t)) (hperD L t) := by
  have hLt : 0 < L - t := by linarith
  have hne : ∀ s : ℝ, 1 + Real.exp (-(L * s)) ≠ 0 := by
    intro s; have := Real.exp_pos (-(L * s)); linarith
  have hm : AEStronglyMeasurable (fun s => s * wL L s) (volume.restrict (Ioi (0 : ℝ))) :=
    (continuous_id.mul (continuous_wL L)).aestronglyMeasurable
  have h1 := hasSum_laplace_shift (ψ := fun s => s * wL L s) hL ht hm (abs_mul_wL_le hL)
  have h2 := hasSum_laplace_shift (ψ := fun s => s * wL L s) hL hLt hm (abs_mul_wL_le hL)
  have hcongr : ∀ {a : ℝ}, 0 < a →
      (∫ s in Ioi (0 : ℝ), s * wL L s * Real.exp (-(s * a)) / (1 - Real.exp (-(L * s))))
        = ∫ s in Ioi (0 : ℝ), Real.exp (-(s * a)) * s / (1 + Real.exp (-(L * s))) := by
    intro a _
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have := wL_div hL hs
    rw [mul_div_right_comm, mul_div_assoc, this]
    ring
  have hint : ∀ {a : ℝ}, 0 < a →
      IntegrableOn (fun s : ℝ => Real.exp (-(s * a)) * s / (1 + Real.exp (-(L * s)))) (Ioi 0) := by
    intro a ha
    refine integrableOn_of_bound (C := 1) ha (Continuous.aestronglyMeasurable
      (Continuous.div (by fun_prop) (by fun_prop) hne)) ?_
    intro s hs
    have hq := Real.exp_pos (-(L * s))
    have hE := Real.exp_pos (-(s * a))
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
    nlinarith [mul_pos hs hE, mul_pos hE hq, mul_pos (mul_pos hs hE) hq]
  have h := h1.sub h2
  rw [hcongr ht, hcongr hLt, ← integral_sub (hint ht) (hint hLt)] at h
  have e : (∫ s in Ioi (0 : ℝ), (Real.exp (-(s * t)) * s / (1 + Real.exp (-(L * s)))
        - Real.exp (-(s * (L - t))) * s / (1 + Real.exp (-(L * s))))) = hperD L t := by
    have h3 := integral_deriv_csc hL ht htL
    rw [← neg_eq_iff_eq_neg, ← integral_neg] at h3
    rw [← h3]
    congr 1
    funext s
    ring
  rw [e] at h
  refine h.congr_fun ?_
  intro m
  unfold UK
  congr 2; ring

end Chenciner.Period
