import OMAStatements.S_mo_207423

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_207423.main := by
  refine ⟨?_, ?_⟩
  · intro u v _
    have key : u ^ 2 + v ^ 2 = (v - Complex.I * u) * (v + Complex.I * u) := by
      linear_combination (u ^ 2) * Complex.I_mul_I
    rw [key, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, neg_mul]
  · intro L
    constructor
    · rintro ⟨p, d, hd, hiso, rfl⟩
      have hd1 : d.1 ≠ 0 := by
        intro h0
        apply hd
        have hd2 : d.2 = 0 := by
          have h2 : d.2 ^ 2 = 0 := by rw [h0] at hiso; simpa using hiso
          exact pow_eq_zero_iff (by norm_num) |>.mp h2
        exact Prod.ext h0 hd2
      have hdir : d.2 = Complex.I * d.1 ∨ d.2 = -(Complex.I * d.1) := by
        have key : d.1 ^ 2 + d.2 ^ 2 = (d.2 - Complex.I * d.1) * (d.2 + Complex.I * d.1) := by
          linear_combination (d.1 ^ 2) * Complex.I_mul_I
        rw [key, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hiso
        exact hiso
      have key2 : (z : ℂ × ℂ) → (z.1 - p.1) / d.1 * d.1 = z.1 - p.1 := fun z =>
        div_mul_cancel₀ _ hd1
      rcases hdir with hdir | hdir
      · left
        refine ⟨p.1 + Complex.I * p.2, ?_⟩
        ext z
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨t, rfl⟩
          show (p.1 + t * d.1) + Complex.I * (p.2 + t * d.2) = p.1 + Complex.I * p.2
          linear_combination (Complex.I * t) * hdir + (t * d.1) * Complex.I_mul_I
        · intro hz
          refine ⟨(z.1 - p.1) / d.1, ?_⟩
          have e1 : p.1 + (z.1 - p.1) / d.1 * d.1 = z.1 := by rw [key2 z]; ring
          have e2 : p.2 + (z.1 - p.1) / d.1 * d.2 = z.2 := by
            rw [hdir, mul_left_comm, key2 z]
            linear_combination Complex.I * hz + (p.2 - z.2) * Complex.I_mul_I
          exact Prod.ext e1.symm e2.symm
      · right
        refine ⟨p.1 - Complex.I * p.2, ?_⟩
        ext z
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨t, rfl⟩
          show (p.1 + t * d.1) - Complex.I * (p.2 + t * d.2) = p.1 - Complex.I * p.2
          linear_combination (-(Complex.I * t)) * hdir + (t * d.1) * Complex.I_mul_I
        · intro hz
          refine ⟨(z.1 - p.1) / d.1, ?_⟩
          have e1 : p.1 + (z.1 - p.1) / d.1 * d.1 = z.1 := by rw [key2 z]; ring
          have e2 : p.2 + (z.1 - p.1) / d.1 * d.2 = z.2 := by
            rw [hdir, mul_neg, mul_left_comm, key2 z]
            linear_combination (-Complex.I) * hz + (p.2 - z.2) * Complex.I_mul_I
          exact Prod.ext e1.symm e2.symm
    · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
      · subst hc
        refine ⟨(c, 0), (1, Complex.I), ?_, ?_, ?_⟩
        · simp [Prod.ext_iff]
        · show (1 : ℂ) ^ 2 + Complex.I ^ 2 = 0
          rw [Complex.I_sq]; ring
        · ext z
          simp only [Set.mem_setOf_eq]
          constructor
          · intro hz
            refine ⟨z.1 - c, ?_⟩
            have e1 : c + (z.1 - c) * 1 = z.1 := by ring
            have e2 : (0 : ℂ) + (z.1 - c) * Complex.I = z.2 := by
              linear_combination Complex.I * hz + (-z.2) * Complex.I_mul_I
            exact Prod.ext e1.symm e2.symm
          · rintro ⟨t, rfl⟩
            show (c + t * 1) + Complex.I * (0 + t * Complex.I) = c
            linear_combination t * Complex.I_mul_I
      · subst hc
        refine ⟨(c, 0), (1, -Complex.I), ?_, ?_, ?_⟩
        · simp [Prod.ext_iff]
        · show (1 : ℂ) ^ 2 + (-Complex.I) ^ 2 = 0
          rw [neg_pow, Complex.I_sq]; ring
        · ext z
          simp only [Set.mem_setOf_eq]
          constructor
          · intro hz
            refine ⟨z.1 - c, ?_⟩
            have e1 : c + (z.1 - c) * 1 = z.1 := by ring
            have e2 : (0 : ℂ) + (z.1 - c) * -Complex.I = z.2 := by
              linear_combination (-Complex.I) * hz + (-z.2) * Complex.I_mul_I
            exact Prod.ext e1.symm e2.symm
          · rintro ⟨t, rfl⟩
            show (c + t * 1) - Complex.I * (0 + t * -Complex.I) = c
            linear_combination t * Complex.I_mul_I
