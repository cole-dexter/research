import OMAStatements.S_oeis_a358612

namespace OMA.P_oeis_a358612
open OMA.S_oeis_a358612

theorem T01 : T 0 1 = 1 := by rw [T]; simp
theorem T02 : T 0 2 = 1 := by rw [T]; simp
theorem wt0 : wt 0 = 0 := by simp [wt]
theorem A1 : A329369 1 = 1 := by decide

end OMA.P_oeis_a358612

open OMA.S_oeis_a358612 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a358612.main) := by
  rintro ⟨-, h2, -⟩
  have h := h2 0 0
  rw [OMA.P_oeis_a358612.wt0, show 2 ^ 0 * (2 * 0 + 1) = 1 by norm_num, OMA.P_oeis_a358612.A1] at h
  rw [show Finset.Icc 1 (0 + 2) = {1, 2} by decide] at h
  rw [Finset.sum_pair (by norm_num), OMA.P_oeis_a358612.T01, OMA.P_oeis_a358612.T02] at h
  norm_num at h
