import OMAStatements.S_oeis_a247489

namespace A247489Aux

open OMA.S_oeis_a247489 Finset

lemma list_prod_range (f : ℕ → ℝ) (k : ℕ) :
    ((List.range k).map f).prod = ∏ j ∈ range k, f j := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.prod_append, ih, prod_range_succ]; simp

lemma reindex (k n m : ℕ) :
    ∏ l ∈ range m, ∏ j ∈ range k, ((k * l + j : ℕ) - (n : ℝ)) =
      ∏ t ∈ range (k * m), ((t : ℝ) - n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih, Nat.mul_succ, prod_range_add]

/-- Product of the Pochhammer symbols over the list (j-n)/c, j < c. -/
lemma prod_poch (c n m : ℕ) :
    ∏ j ∈ range c, poch (((j : ℝ) - n) / c) m =
      (∏ t ∈ range (c * m), ((t : ℝ) - n)) / (c : ℝ) ^ (c * m) := by
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc; simp
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  calc ∏ j ∈ range c, poch (((j : ℝ) - n) / c) m
      = ∏ j ∈ range c, ∏ l ∈ range m, ((((c * l + j : ℕ) : ℝ) - n) / c) := by
        apply prod_congr rfl; intro j _; apply prod_congr rfl; intro l _
        push_cast; field_simp; ring
    _ = (∏ j ∈ range c, ∏ l ∈ range m, (((c * l + j : ℕ) : ℝ) - n)) /
          ∏ j ∈ range c, ∏ l ∈ range m, (c : ℝ) := by
        simp only [prod_div_distrib]
    _ = _ := by
        rw [prod_comm, reindex]
        simp only [prod_const, card_range, ← pow_mul]
        rw [mul_comm m c]

lemma desc_prod (n s : ℕ) (hs : s ≤ n) :
    ∏ t ∈ range s, ((t : ℝ) - n) = (-1) ^ s * (n.descFactorial s : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [prod_range_succ, ih (by omega), Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub (by omega)]
    ring

lemma P_prod (k n m : ℕ) : ((P k n).map (fun p => poch p m)).prod =
    (∏ t ∈ range (k * m), ((t : ℝ) - n)) / (k : ℝ) ^ (k * m) := by
  rw [P, List.map_map]
  rw [show ((fun p => poch p m) ∘ fun j : ℕ => ((j : ℝ) - n) / k) =
    (fun j : ℕ => poch (((j : ℝ) - n) / k) m) from rfl, list_prod_range, prod_poch]

lemma Q_prod (c n m : ℕ) : ((Q (c + 1) n).map (fun q => poch q m)).prod =
    (∏ t ∈ range (c * m), ((t : ℝ) - n)) / (c : ℝ) ^ (c * m) := by
  rw [Q, List.map_map]
  have : ((c + 1 : ℕ) : ℝ) - 1 = (c : ℝ) := by push_cast; ring
  simp only [this, Nat.add_sub_cancel]
  rw [show ((fun q => poch q m) ∘ fun j : ℕ => ((j : ℝ) - n) / c) =
    (fun j : ℕ => poch (((j : ℝ) - n) / c) m) from rfl, list_prod_range, prod_poch]

lemma term_eq (c n m : ℕ) (hm : (c + 1) * m ≤ n) :
    hypTerm (P (c + 1) n) (Q (c + 1) n) (z (c + 1)) m = ((n - c * m).choose m : ℝ) := by
  rw [hypTerm, P_prod, Q_prod, desc_prod _ _ hm, desc_prod _ _ (by nlinarith)]
  have hsplit := Nat.descFactorial_mul_descFactorial (n := n) (show c * m ≤ (c + 1) * m by nlinarith)
  rw [show (c + 1) * m - c * m = m by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]] at hsplit
  rw [← hsplit, Nat.descFactorial_eq_factorial_mul_choose]
  have hB : (n.descFactorial (c * m) : ℝ) ≠ 0 := by
    have := Nat.descFactorial_pos.mpr (show c * m ≤ n by nlinarith) |>.ne'
    exact_mod_cast this
  have hF : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hc1 : ((c + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcc : ∀ e, (c : ℝ) ^ (c * e) ≠ 0 := by
    intro e
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp
    · exact pow_ne_zero _ (by exact_mod_cast h.ne')
  have hz : z (c + 1) ^ m = (-1) ^ m * ((c + 1 : ℕ) : ℝ) ^ ((c + 1) * m) / (c : ℝ) ^ (c * m) := by
    rw [z, Nat.add_sub_cancel, neg_div, neg_pow, div_pow, ← pow_mul, ← pow_mul]
    · push_cast; ring
  rw [hz]
  have hs : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have e1 : (-1 : ℝ) ^ ((c + 1) * m) = (-1) ^ (c * m) * (-1) ^ m := by
    rw [Nat.add_mul, one_mul, pow_add]
  have hpm : ((-1 : ℝ) ^ (c * m)) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [e1]
  push_cast
  field_simp
  linear_combination (((n - c * m).choose m : ℕ) : ℝ) * hs

lemma term_zero (k n m : ℕ) (hm : n < k * m) :
    hypTerm (P k n) (Q k n) (z k) m = 0 := by
  rw [hypTerm, P_prod]
  have : ∏ t ∈ range (k * m), ((t : ℝ) - n) = 0 :=
    prod_eq_zero (i := n) (mem_range.mpr hm) (by ring)
  rw [this]; simp

theorem solve : ∀ k n : ℕ, 1 ≤ k → (k - 1) ^ 2 ≤ n →
    hyp (P k n) (Q k n) (z k) =
      ∑ j ∈ Finset.range (n / k + 1), ((Nat.choose (n - (k - 1) * j) j : ℕ) : ℝ) := by
  intro k n hk _
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
  rw [hyp, tsum_eq_sum (s := range (n / (c + 1) + 1))]
  · apply sum_congr rfl
    intro m hm
    rw [mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega)] at hm
    rw [term_eq c n m (by linarith), Nat.add_sub_cancel]
  · intro m hm
    rw [mem_range, not_lt, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (by omega)] at hm
    exact term_zero _ _ _ (by linarith)

end A247489Aux

open OMA.S_oeis_a247489 in
theorem OMA.solution : type_of% @OMA.S_oeis_a247489.main := A247489Aux.solve
