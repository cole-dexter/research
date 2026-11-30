import OMAStatements.S_oeis_a362065

namespace OMA.P362065
open OMA.S_oeis_a362065

def W (L : List (List Char)) : ℕ := (L.flatten.map letterValue).sum

lemma W_append (A B : List (List Char)) : W (A ++ B) = W A + W B := by
  simp [W, List.flatten_append, List.map_append, List.sum_append]

lemma small_bound : ∀ m, m < 1000 → W (nameBelow1000 m) ≤ 314 := by
  decide +kernel

lemma small_iff : ∀ m, m < 1000 → 1 ≤ m →
    (W (nameBelow1000 m) % m = 0 ↔ m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 16 ∨ m = 134) := by
  decide +kernel

lemma scale_bound : ∀ k, k < 22 → 1 ≤ k → 73 ≤ W [scaleWord k] ∧ W [scaleWord k] ≤ 216 := by
  decide +kernel

lemma name_small (n : ℕ) (h1 : 1 ≤ n) (h : n < 1000) : name n = nameBelow1000 n := by
  rw [name, dif_pos h, if_neg (by omega)]

lemma name_big (n : ℕ) (h : ¬ n < 1000) : name n =
    name (n / 1000 ^ scaleIndex n) ++ [scaleWord (scaleIndex n)] ++
      (if n % 1000 ^ scaleIndex n = 0 then [] else name (n % 1000 ^ scaleIndex n)) := by
  rw [name, dif_neg h]

lemma bound : ∀ n, 1 ≤ n → W (name n) + 216 ≤ 530 * (Nat.log 1000 n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n < 1000
    · rw [name_small n hn h]
      have := small_bound n h
      omega
    · rw [name_big n h]
      set L := Nat.log 1000 n with hL
      set k := scaleIndex n with hk
      have h1 : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; omega)
      have hk1 : 1 ≤ k := by rw [hk]; unfold scaleIndex; omega
      have hk2 : k ≤ L := by rw [hk]; unfold scaleIndex; omega
      have hk3 : k < 22 := by rw [hk]; unfold scaleIndex; omega
      have hpk : 0 < 1000 ^ k := by positivity
      have h3 : 1000 ^ k ≤ n :=
        le_trans (Nat.pow_le_pow_right (by norm_num) hk2) (Nat.pow_log_le_self 1000 (by omega))
      have hlt : n < 1000 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      set q := n / 1000 ^ k with hq
      set r := n % 1000 ^ k with hr
      have hq1 : 1 ≤ q := by
        rw [hq]; exact (Nat.le_div_iff_mul_le hpk).mpr (by omega)
      have hqn : q < n := Nat.div_lt_self (by omega) (Nat.one_lt_pow (by omega) (by norm_num))
      have hqlog : Nat.log 1000 q + k ≤ L := by
        have : q < 1000 ^ (L - k + 1) := by
          rw [hq, Nat.div_lt_iff_lt_mul hpk, ← pow_add]
          rwa [show L - k + 1 + k = L + 1 by omega]
        have := Nat.log_lt_of_lt_pow (by omega) this
        omega
      have hIq := ih q hqn hq1
      have hsc := scale_bound k hk3 hk1
      rw [W_append, W_append]
      by_cases hr0 : r = 0
      · rw [if_pos hr0]
        simp only [W, List.flatten_nil, List.map_nil, List.sum_nil] at *
        nlinarith
      · rw [if_neg hr0]
        have hrlt : r < 1000 ^ k := Nat.mod_lt _ hpk
        have hrn : r < n := lt_of_lt_of_le hrlt h3
        have hrlog : Nat.log 1000 r < k := Nat.log_lt_of_lt_pow hr0 hrlt
        have hIr := ih r hrn (by omega)
        nlinarith

lemma pow_big : ∀ L, 1 ≤ L → 530 * (L + 1) < 1000 ^ L + 216 := by
  intro L hL
  induction L with
  | zero => omega
  | succ L ih =>
    rcases Nat.eq_zero_or_pos L with h0 | hpos
    · subst h0; norm_num
    · have := ih hpos
      rw [pow_succ]
      nlinarith

lemma big_pos (n : ℕ) (h : ¬ n < 1000) : 0 < W (name n) := by
  rw [name_big n h, W_append, W_append]
  have hk1 : 1 ≤ scaleIndex n := by
    have : 1 ≤ Nat.log 1000 n := Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; omega)
    unfold scaleIndex; omega
  have hk3 : scaleIndex n < 22 := by unfold scaleIndex; omega
  have := scale_bound _ hk3 hk1
  omega

end OMA.P362065

open OMA.S_oeis_a362065 in
theorem OMA.solution : type_of% @OMA.S_oeis_a362065.main := by
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hW : letterSum n = OMA.P362065.W (name n) := rfl
  rw [hW]
  by_cases h : n < 1000
  · constructor
    · rintro ⟨h1, h2⟩
      rw [OMA.P362065.name_small n h1 h] at h2
      exact (OMA.P362065.small_iff n h h1).mp h2
    · intro hn
      have h1 : 1 ≤ n := by omega
      refine ⟨h1, ?_⟩
      rw [OMA.P362065.name_small n h1 h]
      exact (OMA.P362065.small_iff n h h1).mpr hn
  · constructor
    · rintro ⟨h1, h2⟩
      exfalso
      have hb := OMA.P362065.bound n h1
      have hL : 1 ≤ Nat.log 1000 n := Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; omega)
      have hp := OMA.P362065.pow_big _ hL
      have hle : 1000 ^ Nat.log 1000 n ≤ n := Nat.pow_log_le_self 1000 (by omega)
      have hpos := OMA.P362065.big_pos n h
      rw [Nat.mod_eq_of_lt (by omega)] at h2
      omega
    · intro hn
      omega

-- The statement statements/oeis-a362065.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).

-- Re-checked against the proof now on main (tools/prooflen.py: shorter, 3226 against 3561).
