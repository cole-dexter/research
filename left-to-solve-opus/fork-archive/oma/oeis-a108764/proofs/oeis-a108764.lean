import OMAStatements.S_oeis_a108764

namespace OMA.S_oeis_a108764

theorem enc_eq (r : ℕ × ℕ) (p0 : ℕ) (h1 : validNumerator r p0)
    (h2 : ∀ p < p0, ¬ validNumerator r p) (h0 : p0 ≠ 0) :
    encode r = p0 * partner r p0 := by
  have hs : sInf {p : ℕ | validNumerator r p} = p0 := by
    apply le_antisymm (Nat.sInf_le h1)
    apply le_csInf ⟨p0, h1⟩
    intro b hb
    by_contra h
    exact h2 b (by omega) hb
  unfold encode
  simp only [hs, if_neg h0]

theorem pp_eq : positivePairs = [(1, 1), (2, 1), (3, 2), (3, 1), (4, 3), (5, 2), (5, 3), (4, 1),
    (5, 4), (7, 3), (8, 5), (7, 2), (7, 5), (8, 3), (7, 4), (5, 1)] := by
  decide

theorem all_mem : ∀ r ∈ positivePairs, encode r ∈ semiprimes := by
  rw [pp_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · rw [enc_eq _ 2 (by decide) (by decide) (by decide)]; decide +kernel
  · rw [enc_eq _ 5 (by decide) (by decide) (by decide)]; decide +kernel
  · rw [enc_eq _ 5 (by decide) (by decide) (by decide)]; decide +kernel
  · rw [enc_eq _ 11 (by decide) (by decide) (by decide)]; decide +kernel
  · rw [enc_eq _ 3 (by decide) (by decide) (by decide)]; decide +kernel
  · rw [enc_eq _ 19 (by decide) (by decide) (by decide)]; decide +kernel
  · rw [enc_eq _ 19 (by decide) (by decide) (by decide)]; decide +kernel
  · rw [enc_eq _ 11 (by decide) (by decide) (by decide)]; decide +kernel
  · rw [enc_eq _ 29 (by decide) (by decide) (by decide)]; decide +kernel
  · rw [enc_eq _ 13 (by decide) (by decide) (by decide)]; decide +kernel
  · rw [enc_eq _ 31 (by decide) (by decide) (by decide)]; decide +kernel
  · rw [enc_eq _ 13 (by decide) (by decide) (by decide)]; decide +kernel
  · rw [enc_eq _ 41 (by decide) (by decide) (by decide)]; decide +kernel
  · rw [enc_eq _ 7 (by decide) (by decide) (by decide)]; decide +kernel
  · rw [enc_eq _ 13 (by decide) (by decide) (by decide)]; decide +kernel
  · rw [enc_eq _ 19 (by decide) (by decide) (by decide)]; decide +kernel

end OMA.S_oeis_a108764

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a108764.main) := by
  intro h
  rw [List.filter_eq_self.mpr (fun r hr => by
    simpa using OMA.S_oeis_a108764.all_mem r hr), OMA.S_oeis_a108764.pp_eq] at h
  simp at h
