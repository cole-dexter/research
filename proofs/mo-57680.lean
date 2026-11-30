import OMAStatements.S_mo_57680

open Matrix OMA.S_mo_57680

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_57680.main) := by
  intro h
  set L : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1] with hL
  set s : ℂ := ⟨3, 3⟩ with hs
  have hM : M s L = !![s - 1, -1; -1, s - 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, hL, Matrix.map_apply]
  have hLB : L = (!![(1:ℝ), 1; 0, 0])ᴴ * !![(1:ℝ), 1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hL, Matrix.mul_apply, Fin.sum_univ_two]
  have hsymm : L.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hL]
  have hpsd : L.PosSemidef := by
    rw [hLB]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hirr : Irred L := by
    rintro ⟨σ, m, hm0, hm2, hz⟩
    have h1 := hz 1 0 (by simp; omega) (by simp; omega)
    have hσ : σ 1 ≠ σ 0 := fun e => by simpa using σ.injective e
    revert h1; generalize σ 1 = a; generalize σ 0 = b; fin_cases a <;> fin_cases b <;> simp [hL]
  have hspec : ∀ μ ∈ spectrum ℂ (M s L), 0 < μ.re := by
    intro μ hμ
    by_contra hneg
    push Not at hneg
    rw [spectrum.mem_iff] at hμ
    apply hμ
    rw [Algebra.algebraMap_eq_smul_one, hM, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rw [Matrix.det_fin_two]
    intro hd
    have hd' : (μ - s) * (μ - s + 2) = 0 := by
      have := hd; simp at this; linear_combination this
    rcases mul_eq_zero.mp hd' with h0 | h0
    · have := congrArg Complex.re h0; simp [hs] at this; linarith
    · have := congrArg Complex.re h0; simp [hs] at this; linarith
  have hinv : (M s L)⁻¹ = !![(⟨2/15, -7/30⟩ : ℂ), ⟨-1/30, -1/15⟩; ⟨-1/30, -1/15⟩, ⟨2/15, -7/30⟩] := by
    apply Matrix.inv_eq_right_inv
    rw [hM]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, hs] <;> norm_num
  have := h 2 L hsymm hpsd (fun i j => by fin_cases i <;> fin_cases j <;> simp [hL]) hirr s (by simp [hs]) hspec 0 1
  rw [hinv] at this
  simp at this
  norm_num at this
