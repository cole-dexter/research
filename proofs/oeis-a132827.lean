import OMAStatements.S_oeis_a132827

namespace A132827Aux
open OMA.S_oeis_a132827

theorem sqrt5_lo : (2 : ℝ) < Real.sqrt 5 := by
  rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem sqrt5_hi : Real.sqrt 5 < 3 := by
  rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem f1 : f 1 = 3 := by
  unfold f
  rw [Nat.floor_eq_iff (by have := sqrt5_lo; positivity)]
  have := sqrt5_lo; have := sqrt5_hi
  constructor <;> push_cast <;> linarith

theorem f2 : f 2 = 6 := by
  unfold f
  rw [Nat.floor_eq_iff (by have := sqrt5_lo; positivity)]
  have := sqrt5_lo; have := sqrt5_hi
  constructor <;> push_cast <;> linarith

theorem f_ge (n : ℕ) (hn : 3 ≤ n) : 8 ≤ f n := by
  unfold f
  apply Nat.le_floor
  have := sqrt5_lo
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  nlinarith

theorem notimg (m : ℕ) (hm : m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 5 ∨ m = 7) :
    0 < m ∧ ¬ ∃ n, 0 < n ∧ f n = m := by
  refine ⟨by omega, ?_⟩
  rintro ⟨n, hn, hfn⟩
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h
  · rw [f1] at hfn; omega
  · rw [f2] at hfn; omega
  · have := f_ge n h; omega

theorem p_start4 : 0 < start 4 ∧ ¬ ∃ n, 0 < n ∧ f n = start 4 := by
  unfold start
  refine Nat.nth_mem (p := fun m => 0 < m ∧ ¬ ∃ n, 0 < n ∧ f n = m) 4 ?_
  intro hfin
  have hsub : ({1, 2, 4, 5, 7} : Finset ℕ) ⊆ hfin.toFinset := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [Set.Finite.mem_toFinset]
    exact notimg m hm
  exact lt_of_lt_of_le (by decide) (Finset.card_le_card hsub)

theorem a14 : a 14 = 6 := by
  have hs : Nat.sqrt (8 * 14 + 1) = 10 := (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm
  unfold a
  simp only [hs]
  decide

end A132827Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a132827.main) := by
  intro h
  have h1 := h 4 0
  simp only [show (4 + 0) * (4 + 0 + 1) / 2 + 4 = 14 by norm_num] at h1
  rw [A132827Aux.a14] at h1
  have hT : OMA.S_oeis_a132827.T 4 0 = OMA.S_oeis_a132827.start 4 := rfl
  rw [hT] at h1
  have := A132827Aux.p_start4
  rw [← h1] at this
  exact this.2 ⟨2, by norm_num, A132827Aux.f2⟩
