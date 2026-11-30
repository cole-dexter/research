import OMAStatements.S_mo_440796

namespace OMA.MO440796Aux
open OMA.S_mo_440796

lemma N_eq (n k : ℕ) : N n k = (n.choose k : ℚ) * ((n + 1).choose k : ℚ) / ((k : ℚ) + 1) := by
  unfold N
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma ch (m r : ℕ) : (m.choose (r + 1) : ℚ) * ((r : ℚ) + 1) = (m.choose r : ℚ) * ((m : ℚ) - r) ∨ m < r := by
  rcases le_or_gt r m with h | h
  · left
    have := Nat.choose_succ_right_eq m r
    have h2 : ((m - r : ℕ) : ℚ) = (m : ℚ) - r := by push_cast [Nat.cast_sub h]; ring
    rw [← h2]; exact_mod_cast this
  · right; exact h

lemma ch' (m r : ℕ) (h : r ≤ m) : (m.choose (r + 1) : ℚ) = (m.choose r : ℚ) * ((m : ℚ) - r) / ((r : ℚ) + 1) := by
  rcases ch m r with h1 | h1
  · rw [eq_div_iff (by positivity)]; exact h1
  · omega

lemma ch2 (m r : ℕ) : ((m + 1).choose (r + 1) : ℚ) = ((m : ℚ) + 1) * (m.choose r : ℚ) / ((r : ℚ) + 1) := by
  have := Nat.add_one_mul_choose_eq m r
  rw [eq_div_iff (by positivity)]
  have : ((m + 1 : ℕ) : ℚ) * (m.choose r : ℚ) = ((m + 1).choose (r + 1) : ℚ) * ((r + 1 : ℕ) : ℚ) := by
    exact_mod_cast this
  push_cast at this; linarith

lemma ch3 (m r : ℕ) (h : r ≤ m) : ((m + 1).choose r : ℚ) = ((m : ℚ) + 1) * (m.choose r : ℚ) / ((m : ℚ) + 1 - r) := by
  have := Nat.choose_mul_succ_eq m r
  have hpos : (0 : ℚ) < (m : ℚ) + 1 - r := by
    have : (r : ℚ) ≤ m := by exact_mod_cast h
    linarith
  rw [eq_div_iff hpos.ne']
  have h2 : ((m + 1 - r : ℕ) : ℚ) = (m : ℚ) + 1 - r := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h3 : (m.choose r : ℚ) * ((m + 1 : ℕ) : ℚ) = ((m + 1).choose r : ℚ) * ((m + 1 - r : ℕ) : ℚ) := by
    exact_mod_cast this
  rw [h2] at h3; push_cast at h3; linarith

end OMA.MO440796Aux

open OMA.S_mo_440796 OMA.MO440796Aux in
theorem OMA.solution : type_of% @OMA.S_mo_440796.main := by
  refine ⟨?_, ?_⟩
  · intro k
    rcases k with _ | k
    · simp [N]
    · simp [N]
  · intro n k
    simp only [N_eq, Nat.cast_choose_two]
    rcases k with _ | j
    · simp only [if_true, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_add,
        Nat.choose_one_right]
      push_cast
      ring
    · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      rcases le_or_gt j n with hj | hj
      · have hsub : ((2 * (n + 1) + 2 - (j + 1) : ℕ) : ℚ) = 2 * (n : ℚ) + 3 - j := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hsub]
        rw [show j + 1 + 1 = (j + 1) + 1 from rfl]
        rcases lt_or_eq_of_le hj with hj' | hj'
        · rw [ch' n (j + 1) hj', ch' (n + 1) (j + 1) (by omega), ch' n j hj, ch' (n + 1) j (by omega),
            ch2 (n + 1) j, ch3 n j hj]
          have hj2 : (j : ℚ) < n := by exact_mod_cast hj'
          have hne : (n : ℚ) + 1 - j ≠ 0 := by linarith
          push_cast
          field_simp
          ring
        · subst hj'
          have e1 : j.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have e2 : j.choose (j + 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp only [e1, e2, Nat.choose_self, Nat.choose_succ_self_right, ch2, Nat.cast_zero,
            zero_mul, mul_zero, zero_div, Nat.cast_one]
          push_cast
          field_simp
          ring
      · have f1 : (n + 1).choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have f2 : n.choose j = 0 := Nat.choose_eq_zero_of_lt hj
        have f3 : n.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have f4 : n.choose (j + 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [f1, f2, f3, f4]
