import OMAStatements.S_mo_439675

open OMA.S_mo_439675 in
theorem OMA.solution : type_of% @OMA.S_mo_439675.main := by
  intro S
  refine ⟨by decide, ?_, ?_, ?_⟩
  · unfold CoprimeFree
    decide
  · unfold CoprimeFree
    decide
  · intro p hp hle
    interval_cases p <;> decide
