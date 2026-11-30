import OMAStatements.S_mo_372134

open OMA.S_mo_372134 in
theorem OMA.solution : type_of% @OMA.S_mo_372134.main := by
  intro n hn h
  have hs : ((ArithmeticFunction.sigma 1 n : ℕ) : ℚ) = 2 * n := by exact_mod_cast h
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
  have hd : (E n).Δ = 64 * (n : ℚ) ^ 2 * (n + 2) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, E, hs]
    field_simp
    ring
  have hc : (E n).c₄ = 16 * ((n : ℚ) ^ 2 + 2 * n + 4) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, E, hs]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd]; positivity
  · rw [hc, hd]
    field_simp
    ring
  · rw [WeierstrassCurve.Affine.equation_iff]
    simp only [E, hs]
    field_simp
    ring
  · rw [WeierstrassCurve.Affine.equation_iff]
    simp only [E, hs]
    field_simp
    ring
