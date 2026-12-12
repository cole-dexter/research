import OMAStatements.S_mo_338869

namespace OMA.P338869

lemma roots_ok (z : ℂ) (h : z ^ 2 + 1 / 2 = 0) : z.im ≠ 0 ∧ ‖z‖ < 1 := by
  have hz2 : z ^ 2 = -1 / 2 := by linear_combination h
  constructor
  · intro him
    have hre : z = (z.re : ℂ) := by
      apply Complex.ext <;> simp [him]
    rw [hre] at hz2
    have : ((z.re : ℂ) ^ 2).re = (-1 / 2 : ℂ).re := by rw [hz2]
    simp [pow_two] at this
    nlinarith [mul_self_nonneg z.re]
  · have hn : ‖z‖ ^ 2 = 1 / 2 := by
      rw [← norm_pow, hz2]
      norm_num
    nlinarith [norm_nonneg z]

end OMA.P338869

open OMA.S_mo_338869 OMA.P338869 in
theorem OMA.solution : type_of% @OMA.S_mo_338869.main := by
  refine ⟨!![0, 3; -1 / 6, 0], !![0, 1 / 6; -3, 0], ?_, ?_, ?_⟩
  · intro z hz
    apply roots_ok
    rw [Matrix.charpoly_fin_two] at hz
    simp [Matrix.trace_fin_two, Matrix.det_fin_two] at hz
    linear_combination hz
  · intro z hz
    apply roots_ok
    rw [Matrix.charpoly_fin_two] at hz
    simp [Matrix.trace_fin_two, Matrix.det_fin_two] at hz
    linear_combination hz
  · intro x hx
    have hAB : (!![0, 3; -1 / 6, 0] * !![0, 1 / 6; -3, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![-9, -1 / 36] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have key : ∀ n : ℕ, |Matrix.mulVec ((Matrix.diagonal ![(-9 : ℝ), -1 / 36]) ^ n) x 0| =
        9 ^ n * |x 0| := by
      intro n
      rw [Matrix.diagonal_pow, Matrix.mulVec_diagonal]
      simp [abs_mul, abs_pow]
    simp only [hAB, key]
    apply Filter.Tendsto.atTop_mul_const (abs_pos.mpr hx)
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
