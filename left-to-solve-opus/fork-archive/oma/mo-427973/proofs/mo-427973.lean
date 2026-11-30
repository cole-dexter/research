import OMAStatements.S_mo_427973

open OMA.S_mo_427973 in
theorem OMA.solution : type_of% @OMA.S_mo_427973.main := by
  refine ⟨?_, fun q l => by ring⟩
  intro q l hq
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq
  have hs0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have key : l ^ 2 + q ^ 2 - 2 * l * q - 2 * l - 2 * q + 1 =
      (l - (q + 1)) ^ 2 - (2 * Real.sqrt q) ^ 2 := by
    rw [mul_pow, hs]; ring
  rw [key, sub_nonpos, sq_le_sq, abs_le, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * Real.sqrt q)]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
