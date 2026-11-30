import OMAStatements.S_oeis_a069884

open OMA.S_oeis_a069884 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a069884.main) := by
  rintro ⟨a, hs, C, hC⟩
  obtain ⟨⟨h1, -, k, hk⟩, -⟩ := (hs (C + 2) (by omega)).1
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k <;> simp at hk <;> omega
    · exact h
  have h3 : 2 ^ (C + 2) ≤ k ^ (C + 2) := Nat.pow_le_pow_left hk2 _
  have h4 : C < 2 ^ (C + 2) := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := hC (C + 2) (by omega)
  omega
