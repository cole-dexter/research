import OMAStatements.S_mo_304087

open OMA.S_mo_304087 in
theorem OMA.solution : type_of% @OMA.S_mo_304087.main := by
  intro n hn x y z h
  have hy : y = -1 - x := by linarith
  subst hy
  interval_cases n <;>
    simp [Finset.sum_range_succ, gbinom, descPochhammer_succ_eval, Nat.factorial] <;> ring
