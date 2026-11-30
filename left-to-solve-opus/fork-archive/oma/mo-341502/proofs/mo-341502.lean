import OMAStatements.S_mo_341502

open OMA.S_mo_341502 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_341502.main) := by
  intro h
  set L : Set ℝ := {x | Liouville x}
  have hop : ∀ n : ℕ, IsOpenMap (Real.sinh^[n]) := by
    intro n
    induction n with
    | zero => simpa using IsOpenMap.id
    | succ n ih =>
      rw [Function.iterate_succ]
      exact ih.comp Real.sinhHomeomorph.isOpenMap
  have hcont : ∀ n : ℕ, Continuous (Real.sinh^[n]) := fun n => Real.continuous_sinh.iterate n
  set A : Set ℝ := ⋂ n : ℕ, (Real.sinh^[n]) ⁻¹' L
  have hG : IsGδ A := IsGδ.iInter fun n => IsGδ.setOfPred_liouville.preimage (hcont n)
  have hD : Dense A := dense_iInter_of_Gδ (fun n => IsGδ.setOfPred_liouville.preimage (hcont n))
    (fun n => dense_liouville.preimage (hop n))
  have hna : ¬ ∃ g : ℝ →ᵃ[ℝ] ℝ, ∀ x, Real.sinh x = g x := by
    rintro ⟨g, hg⟩
    have key : ∀ x : ℝ, g x = x * g.linear 1 + g 0 := by
      intro x
      have h1 := g.linearMap_vsub x 0
      simp only [vsub_eq_sub, sub_zero] at h1
      have h2 : g.linear x = x * g.linear 1 := by
        rw [show x = x • (1:ℝ) by simp, map_smul, smul_eq_mul]; simp
      linarith
    have e0 := hg 0; have e1 := hg 1; have e2 := hg 2
    rw [key] at e0 e1 e2
    simp at e0
    have : Real.sinh 2 = 2 * Real.sinh 1 := by linarith
    rw [show (2:ℝ) = 2 * 1 by norm_num, Real.sinh_two_mul] at this
    have hs := Real.sinh_pos_iff.mpr (one_pos : (0:ℝ) < 1)
    have hc := Real.one_lt_cosh.mpr (one_ne_zero : (1:ℝ) ≠ 0)
    nlinarith
  have := h ℝ Real.sinh Real.sinh_injective Real.continuous_sinh hna A hD hG MeasureTheory.volume
    (fun x => MeasureTheory.measure_singleton x) (fun U hU hne => hU.measure_pos MeasureTheory.volume hne)
  have hsub : Lᶜ ⊆ (orb Real.sinh A)ᶜ := by
    apply Set.compl_subset_compl.mpr
    intro y hy
    simp only [orb, Set.mem_iUnion, Set.mem_range] at hy
    obtain ⟨a, ha, n, rfl⟩ := hy
    exact Set.mem_iInter.mp ha n
  have h0 : MeasureTheory.volume Lᶜ = 0 := MeasureTheory.measure_mono_null hsub this
  have : MeasureTheory.volume (Set.univ : Set ℝ) = 0 := by
    rw [← Set.union_compl_self L]
    exact MeasureTheory.measure_union_null volume_setOfPred_liouville h0
  simp at this
