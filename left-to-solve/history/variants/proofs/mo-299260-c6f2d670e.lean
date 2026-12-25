import OMAStatements.S_mo_299260

open OMA.S_mo_299260 in
theorem OMA.solution : type_of% @OMA.S_mo_299260.main := by
  intro H L _ _ _ G f
  have tw : ∀ (x : L) (k : H →* L) (h : H), twist x k h = x * k h * x⁻¹ := by
    intro x k h; simp [twist, MulAut.conj_apply]
  refine ⟨?_, ?_⟩
  · ext g
    simp only [Set.mem_setOf_eq]
    rw [MonoidHom.ext_iff, Subgroup.mem_centralizer_iff]
    constructor
    · intro hg x hx
      obtain ⟨h, rfl⟩ := hx
      have hh := hg h
      rw [tw] at hh
      rw [mul_inv_eq_iff_eq_mul] at hh
      exact hh.symm
    · intro hg h
      rw [tw, mul_inv_eq_iff_eq_mul]
      exact (hg (f h) ⟨h, rfl⟩).symm
  · intro a b _ _
    constructor
    · rintro ⟨g, hg⟩
      set w : L := b⁻¹ * (g : L) * a with hw
      have hww : ∀ h, w * f h * w⁻¹ = f h := by
        intro h
        have e := MonoidHom.ext_iff.mp hg h
        simp only [tw] at e
        have hrw : w * f h * w⁻¹
            = b⁻¹ * ((g : L) * (a * f h * a⁻¹) * (g : L)⁻¹) * b := by
          rw [hw]; group
        rw [hrw, e]; group
      refine ⟨g, ⟨w⁻¹, ?_⟩, ?_⟩
      · rw [Subgroup.mem_centralizer_iff]
        rintro _ ⟨h, rfl⟩
        have h1 : w * f h = f h * w := by
          have := hww h; rw [mul_inv_eq_iff_eq_mul] at this; exact this
        rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← h1]; group
      · show (b : L) = (g : L) * a * w⁻¹
        rw [hw]; group
    · rintro ⟨g, c, rfl⟩
      refine ⟨g, ?_⟩
      ext h
      simp only [tw]
      symm
      have hc : (c : L) * f h * (c : L)⁻¹ = f h := by
        have := c.2
        rw [Subgroup.mem_centralizer_iff] at this
        rw [mul_inv_eq_iff_eq_mul]
        exact (this (f h) ⟨h, rfl⟩).symm
      calc (g : L) * a * (c : L) * f h * ((g : L) * a * (c : L))⁻¹
          = (g : L) * (a * ((c : L) * f h * (c : L)⁻¹) * a⁻¹) * (g : L)⁻¹ := by group
        _ = (g : L) * (a * f h * a⁻¹) * (g : L)⁻¹ := by rw [hc]
