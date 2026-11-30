import OMAStatements.S_oeis_a078109

namespace OMA.A078109P
open OMA.S_oeis_a078109

lemma rec' (n t : ℕ) (ht : 1 ≤ t) :
    u n (t + 3) = |u n (t + 2) - u n (t + 1) - u n t| := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  show u n (s + 4) = _
  rw [u]

lemma odd_pos (n : ℕ) : ∀ k, 1 ≤ k → u n k % 2 = 1 ∧ 1 ≤ u n k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro hk
    match k, hk with
    | 1, _ => simp [u]
    | 2, _ => simp [u]
    | 3, _ => simp [u]
    | s + 4, _ =>
      obtain ⟨o1, _⟩ := IH (s + 1) (by omega) (by omega)
      obtain ⟨o2, _⟩ := IH (s + 2) (by omega) (by omega)
      obtain ⟨o3, _⟩ := IH (s + 3) (by omega) (by omega)
      rw [u]
      rcases abs_cases (u n (s + 3) - u n (s + 2) - u n (s + 1)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        rw [h] <;> omega

def Goal (n : ℕ) : Prop :=
  ∃ m : ℕ, ∀ k : ℕ, m < k → u n (k + 2) = u n k ∧ u n (k + 1) ≠ u n k

lemma final (n t : ℕ) (ht : 1 ≤ t) (h1 : u n (t + 2) = u n t) (h2 : u n (t + 1) ≠ u n t) :
    Goal n := by
  have key : ∀ j, t ≤ j → u n (j + 2) = u n j ∧ u n (j + 1) ≠ u n j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact ⟨h1, h2⟩
    | succ j hj ih =>
      have hr := rec' n j (by omega)
      have hp := (odd_pos n (j + 1) (by omega)).2
      refine ⟨?_, ?_⟩
      · show u n (j + 3) = u n (j + 1)
        rw [hr, ih.1, show u n j - u n (j + 1) - u n j = -u n (j + 1) by ring, abs_neg,
          abs_of_nonneg (by linarith : (0 : ℤ) ≤ u n (j + 1))]
      · show u n (j + 2) ≠ u n (j + 1)
        rw [ih.1]; exact fun h => ih.2 h.symm
  exact ⟨t, fun k hk => key k hk.le⟩

lemma key (n : ℕ) : ∀ d : ℕ, ∀ t : ℕ, 1 ≤ t → |u n (t + 2) - u n t| = d → 0 < d → Goal n := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
    have plus : ∀ q : ℕ, ∀ t : ℕ, 1 ≤ t → u n (t + 2) - u n t = d → u n (t + 1) = q →
        0 < d → Goal n := by
      intro q
      induction q using Nat.strong_induction_on with
      | _ q IHq =>
        intro t ht hd hq hdpos
        have r3 := rec' n t ht
        have pa := (odd_pos n t ht).2
        have pb := (odd_pos n (t + 1) (by omega)).2
        have pc := (odd_pos n (t + 2) (by omega)).2
        by_cases hqd : (d : ℤ) ≤ q
        · have e3 : u n (t + 3) = q - d := by
            rw [r3, show u n (t + 2) - u n (t + 1) - u n t = (d : ℤ) - q by linarith,
              abs_of_nonpos (by linarith)]
            ring
          have r4 := rec' n (t + 1) (by omega)
          have e4 : u n (t + 4) = u n (t + 2) + d := by
            rw [show t + 1 + 3 = t + 4 by ring, show t + 1 + 2 = t + 3 by ring,
              show t + 1 + 1 = t + 2 by ring] at r4
            rw [r4, e3, hq, show (q : ℤ) - d - u n (t + 2) - q = -(u n (t + 2) + d) by ring,
              abs_neg, abs_of_nonneg (by linarith)]
          have hqd' : d ≤ q := by exact_mod_cast hqd
          apply IHq (q - d) (by omega) (t + 2) (by omega)
          · rw [show t + 2 + 2 = t + 4 by ring, e4]; ring
          · rw [show t + 2 + 1 = t + 3 by ring, e3]; push_cast [hqd']; ring
          · exact hdpos
        · rw [not_le] at hqd
          have e3 : u n (t + 3) = d - q := by
            rw [r3, show u n (t + 2) - u n (t + 1) - u n t = (d : ℤ) - q by linarith,
              abs_of_nonneg (by linarith)]
          by_cases h0 : (d : ℤ) = 2 * q
          · apply final n (t + 1) (by omega)
            · rw [show t + 1 + 2 = t + 3 by ring, e3, hq]; linarith
            · rw [show t + 1 + 1 = t + 2 by ring, hq]; intro h; linarith
          · have hq1 : (1 : ℤ) ≤ q := by rw [← hq]; exact pb
            rcases lt_or_gt_of_ne h0 with hlt | hgt
            · apply IH (2 * q - d) (by omega) (t + 1) (by omega)
              · rw [show t + 1 + 2 = t + 3 by ring, e3, hq]
                have : d ≤ 2 * q := by exact_mod_cast hlt.le
                rw [show (d : ℤ) - q - q = -((2 * q - d : ℕ) : ℤ) by push_cast [this]; ring,
                  abs_neg, abs_of_nonneg (by positivity)]
              · have : d < 2 * q := by exact_mod_cast hlt
                omega
            · apply IH (d - 2 * q) (by omega) (t + 1) (by omega)
              · rw [show t + 1 + 2 = t + 3 by ring, e3, hq]
                have : 2 * q ≤ d := by exact_mod_cast hgt.le
                rw [show (d : ℤ) - q - q = ((d - 2 * q : ℕ) : ℤ) by push_cast [this]; ring,
                  abs_of_nonneg (by positivity)]
              · have : 2 * q < d := by exact_mod_cast hgt
                omega
    intro t ht hδ hdpos
    have pb := (odd_pos n (t + 1) (by omega)).2
    by_cases hs : u n t ≤ u n (t + 2)
    · rw [abs_of_nonneg (by linarith)] at hδ
      exact plus (u n (t + 1)).toNat t ht hδ (Int.toNat_of_nonneg (by linarith)).symm hdpos
    · rw [not_le] at hs
      rw [abs_of_neg (by linarith)] at hδ
      have r3 := rec' n t ht
      have pc := (odd_pos n (t + 2) (by omega)).2
      have e3 : u n (t + 3) = u n (t + 1) + d := by
        rw [r3, show u n (t + 2) - u n (t + 1) - u n t = -(u n (t + 1) + d) by linarith,
          abs_neg, abs_of_nonneg (by linarith)]
      exact plus (u n (t + 2)).toNat (t + 1) (by omega)
        (by rw [show t + 1 + 2 = t + 3 by ring, e3]; ring)
        (Int.toNat_of_nonneg (by linarith)).symm hdpos

end OMA.A078109P

open OMA.S_oeis_a078109 in
theorem OMA.solution : type_of% @OMA.S_oeis_a078109.main := by
  intro n hn
  apply OMA.A078109P.key n (2 * n) 1 le_rfl _ (by omega)
  show |u n 3 - u n 1| = _
  simp [u]
