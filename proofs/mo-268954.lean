import OMAStatements.S_mo_268954

namespace OMA.S_mo_268954

open MeasureTheory

/-- Integrability of the weight on `[0, t]`, via an explicit antiderivative. -/
lemma pr_weight_int (m : ℕ) (hm : 2 ≤ m) (t : ℝ) (ht : 0 < t) :
    IntervalIntegrable (fun r : ℝ => (t ^ 2 - r ^ 2) ^ (((m : ℝ) - 3) / 2) * r) volume 0 t := by
  set p : ℝ := ((m : ℝ) - 1) / 2 with hp
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp0 : 0 < p := by rw [hp]; linarith
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  apply intervalIntegral.integrableOn_deriv_of_nonneg
    (g := fun r : ℝ => -(1 / (2 * p)) * (t ^ 2 - r ^ 2) ^ p)
  · apply Continuous.continuousOn
    exact continuous_const.mul
      ((continuous_const.sub (continuous_pow 2)).rpow_const (fun _ => Or.inr hp0.le))
  · intro r hr
    have hpos : 0 < t ^ 2 - r ^ 2 := by
      have := hr.1; have := hr.2; nlinarith
    have h1 : HasDerivAt (fun r : ℝ => t ^ 2 - r ^ 2) (-((2 : ℕ) * r ^ (2 - 1))) r :=
      (hasDerivAt_pow 2 r).const_sub _
    have h2 := (h1.rpow_const (p := p) (Or.inl hpos.ne')).const_mul (-(1 / (2 * p)))
    have e : ((m : ℝ) - 3) / 2 = p - 1 := by rw [hp]; ring
    rw [e]
    refine h2.congr_deriv ?_
    push_cast
    field_simp
  · intro r hr
    have hpos : 0 ≤ t ^ 2 - r ^ 2 := by
      have := hr.1; have := hr.2; nlinarith
    exact mul_nonneg (Real.rpow_nonneg hpos _) hr.1.le

end OMA.S_mo_268954

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_268954.main := by
  intro m hm D hDo _ P hP φ hφ
  have hcont : ContinuousAt φ P :=
    ((hφ 0).continuousOn).continuousAt (hDo.mem_nhds hP)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont 1 one_pos
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere
  set C : ℝ := |1 / OMA.S_mo_268954.omega m| * ((‖φ P‖ + 1) * σ.real Set.univ) with hC
  have hC0 : 0 ≤ C := by
    rw [hC]; exact mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) measureReal_nonneg)
  have hQ : ∀ r : ℝ, 0 ≤ r → r < δ → ‖OMA.S_mo_268954.Q φ P r‖ ≤ C := by
    intro r hr0 hrδ
    unfold OMA.S_mo_268954.Q
    rw [norm_mul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply norm_integral_le_of_norm_le_const
    refine Filter.Eventually.of_forall (fun β => ?_)
    have hβ : ‖(β : EuclideanSpace ℝ (Fin m))‖ = 1 := by simp
    have hd : dist (P + r • (β : EuclideanSpace ℝ (Fin m))) P < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hβ, mul_one, Real.norm_eq_abs,
        abs_of_nonneg hr0]
      exact hrδ
    have := hball hd
    rw [dist_eq_norm] at this
    calc ‖φ (P + r • (β : EuclideanSpace ℝ (Fin m)))‖
        = ‖(φ (P + r • (β : EuclideanSpace ℝ (Fin m))) - φ P) + φ P‖ := by ring_nf
      _ ≤ ‖φ (P + r • (β : EuclideanSpace ℝ (Fin m))) - φ P‖ + ‖φ P‖ := norm_add_le _ _
      _ ≤ ‖φ P‖ + 1 := by linarith
  apply Asymptotics.IsBigO.of_bound (|1 / ((m - 2).factorial : ℝ)| * C)
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo 0 δ :=
    Ioo_mem_nhdsGT hδ
  filter_upwards [hev] with t ht
  obtain ⟨ht0, htδ⟩ := ht
  have hint := OMA.S_mo_268954.pr_weight_int m hm t ht0
  have hw : ∀ r ∈ Set.Icc 0 t, 0 ≤ (t ^ 2 - r ^ 2) ^ (((m : ℝ) - 3) / 2) * r := by
    intro r hr
    have : 0 ≤ t ^ 2 - r ^ 2 := by have := hr.1; have := hr.2; nlinarith
    exact mul_nonneg (Real.rpow_nonneg this _) hr.1
  have hI0 : 0 ≤ ∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ (((m : ℝ) - 3) / 2) * r :=
    intervalIntegral.integral_nonneg ht0.le hw
  unfold OMA.S_mo_268954.v
  rw [norm_mul, Real.norm_of_nonneg hI0, Real.norm_eq_abs, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc ‖∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ (((m : ℝ) - 3) / 2) * r * OMA.S_mo_268954.Q φ P r‖
      ≤ ∫ r in (0 : ℝ)..t, C * ((t ^ 2 - r ^ 2) ^ (((m : ℝ) - 3) / 2) * r) := by
        apply intervalIntegral.norm_integral_le_of_norm_le ht0.le _ (hint.const_mul C)
        refine Filter.Eventually.of_forall (fun r hr => ?_)
        have hwr := hw r ⟨hr.1.le, hr.2⟩
        rw [norm_mul, Real.norm_of_nonneg hwr, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hQ r hr.1.le (lt_of_le_of_lt hr.2 htδ)) hwr
    _ = C * ∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ (((m : ℝ) - 3) / 2) * r :=
        intervalIntegral.integral_const_mul _ _
