import OMAStatements.S_oeis_a330155

namespace OMA.Aux_oeis_a330155
open OMA.S_oeis_a330155

def rot (l : List ℕ) : List ℕ :=
  match l.reverse with
  | [] => []
  | b :: rest => b :: rest.reverse

lemma step_eq (l : List ℕ) : step l = rot (l.eraseIdx ((l.length + 1) / 2 - 1)) := rfl

lemma rot_length (l : List ℕ) : (rot l).length = l.length := by
  unfold rot
  split
  · rename_i h
    rw [List.reverse_eq_nil_iff] at h
    simp [h]
  · rename_i b rest h
    rw [List.reverse_eq_cons_iff] at h
    simp [h]

lemma rot_get (l : List ℕ) (q : ℕ) (hq : q < l.length) :
    (rot l)[q]? = if q = 0 then l[l.length - 1]? else l[q - 1]? := by
  unfold rot
  split
  · rename_i h
    rw [List.reverse_eq_nil_iff] at h
    simp [h] at hq
  · rename_i b rest h
    rw [List.reverse_eq_cons_iff] at h
    subst h
    rcases q with _ | q
    · simp
    · simp only [List.length_append, List.length_reverse, List.length_singleton] at hq
      have hq' : q < rest.reverse.length := by simp; omega
      simp [List.getElem?_append_left hq']

def back (s p : ℕ) : ℕ :=
  if (if p = 0 then s - 1 else p - 1) < (s + 2) / 2 - 1 then (if p = 0 then s - 1 else p - 1)
  else (if p = 0 then s - 1 else p - 1) + 1

lemma step_length (L : List ℕ) : (step L).length = L.length - 1 := by
  rw [step_eq, rot_length, List.length_eraseIdx]
  split <;> omega

lemma step_get (L : List ℕ) (s p : ℕ) (hL : L.length = s + 1) (hp : p < s) :
    (step L)[p]? = L[back s p]? := by
  have hlen : (L.eraseIdx ((L.length + 1) / 2 - 1)).length = s := by
    rw [List.length_eraseIdx]; split <;> omega
  have key : ∀ i, (L.eraseIdx ((L.length + 1) / 2 - 1))[i]? =
      L[if i < (s + 2) / 2 - 1 then i else i + 1]? := by
    intro i
    rw [List.getElem?_eraseIdx, hL]
    split_ifs <;> rfl
  rw [step_eq, rot_get _ _ (by omega), hlen, key, key]
  unfold back
  by_cases hp0 : p = 0
  · simp only [hp0, if_true]
  · simp only [hp0, if_false]

def F (m : ℕ) : ℕ → ℕ → ℕ
  | 0, q => q
  | t + 1, q => back (m + t) (F m t q)

lemma F_lt (m q : ℕ) (hq : q < m) : ∀ t, F m t q < m + t
  | 0 => by simpa [F] using hq
  | t + 1 => by
      have := F_lt m q hq t
      simp only [F, back]
      split_ifs <;> omega

lemma iter_length : ∀ t (L : List ℕ), (step^[t] L).length = L.length - t
  | 0, L => by simp
  | t + 1, L => by
      rw [Function.iterate_succ_apply, iter_length t, step_length]; omega

lemma iter_get (m : ℕ) : ∀ t (L : List ℕ), L.length = m + t → ∀ q < m,
    (step^[t] L)[q]? = L[F m t q]?
  | 0, L, _, q, _ => by simp [F]
  | t + 1, L, hL, q, hq => by
      rw [Function.iterate_succ_apply, iter_get m t (step L) (by rw [step_length]; omega) q hq]
      rw [step_get L (m + t) (F m t q) (by omega) (F_lt m q hq t)]
      rfl

lemma T_eq (m t : ℕ) (hm : 1 ≤ m) : T (m + t) (t + 1) = F m t ((m + 1) / 2 - 1) + 1 := by
  simp only [T, Nat.add_sub_cancel]
  rw [List.getD_eq_getElem?_getD, iter_length, List.length_range']
  have h1 : m + t - t = m := by omega
  rw [h1, iter_get m t _ (by simp) _ (by omega)]
  rw [List.getElem?_range' (F_lt m _ (by omega) t)]
  simp
  omega

lemma G_pos (m : ℕ) : 1 ≤ G m := by unfold G; split_ifs <;> omega

lemma G_eq (m : ℕ) (hm : 1 ≤ m) : G m + 1 = m + z m := by unfold G z; split_ifs <;> omega

lemma C_zero (m : ℕ) : C m 0 = z m := by simp [C]

lemma C_succ (m x : ℕ) : C m (x + 1) = C m x + 2 * (G m * 3 ^ x) := by
  unfold C
  rcases x with _ | x
  · simp [B]; omega
  · simp [B, Finset.sum_range_succ]; ring

lemma D_succ (m x : ℕ) : D m (x + 1) = G m * 3 ^ x := by simp [D]

lemma inv (m : ℕ) (hm : 1 ≤ m) : ∀ x, m + C m x = G m * 3 ^ x + 1
  | 0 => by rw [C_zero]; have := G_eq m hm; simp; omega
  | x + 1 => by
      rw [C_succ]
      have h := inv m hm x
      have h3 : G m * 3 ^ (x + 1) = 3 * (G m * 3 ^ x) := by ring
      rw [h3]
      generalize G m * 3 ^ x = E at *
      omega

lemma E_pos (m x : ℕ) : 1 ≤ G m * 3 ^ x := by
  have := G_pos m
  have : 1 ≤ 3 ^ x := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

lemma phase0 (m : ℕ) (hm : 1 ≤ m) : ∀ t, t < z m → F m t ((m + 1) / 2 - 1) = z m - 1 - t
  | 0, _ => by simp [F, z]
  | t + 1, ht => by
      rw [F, phase0 m hm t (by omega)]
      unfold back
      unfold z at *
      split_ifs <;> omega

lemma start_zero (m : ℕ) (hm : 1 ≤ m) : F m (C m 0) ((m + 1) / 2 - 1) = G m * 3 ^ 0 := by
  have hz : 1 ≤ z m := by unfold z; omega
  have hG := G_eq m hm
  rw [C_zero]
  have h0 := phase0 m hm (z m - 1) (by omega)
  have : z m = (z m - 1) + 1 := by omega
  rw [this, F, h0]
  simp only [pow_zero, mul_one]
  unfold back
  split_ifs <;> omega

lemma phase_from_start (m : ℕ) (hm : 1 ≤ m) (x : ℕ)
    (hstart : F m (C m x) ((m + 1) / 2 - 1) = G m * 3 ^ x) :
    ∀ j, j < 2 * (G m * 3 ^ x) → F m (C m x + j) ((m + 1) / 2 - 1) =
      if j < G m * 3 ^ x then G m * 3 ^ x else 2 * (G m * 3 ^ x) - j - 1 := by
  have hE := E_pos m x
  have hinv := inv m hm x
  intro j
  induction j with
  | zero => intro _; simp only [Nat.add_zero, hstart]; rw [if_pos (by omega)]
  | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      show F m ((C m x + j) + 1) ((m + 1) / 2 - 1) = _
      rw [F, ih']
      generalize G m * 3 ^ x = E at *
      unfold back
      split_ifs <;> omega

lemma phase (m : ℕ) (hm : 1 ≤ m) : ∀ x, F m (C m x) ((m + 1) / 2 - 1) = G m * 3 ^ x ∧
    ∀ j, j < 2 * (G m * 3 ^ x) → F m (C m x + j) ((m + 1) / 2 - 1) =
      if j < G m * 3 ^ x then G m * 3 ^ x else 2 * (G m * 3 ^ x) - j - 1
  | 0 => ⟨start_zero m hm, phase_from_start m hm 0 (start_zero m hm)⟩
  | x + 1 => by
      have ⟨_, hph⟩ := phase m hm x
      have hE := E_pos m x
      have hinv := inv m hm x
      have hlast := hph (2 * (G m * 3 ^ x) - 1) (by omega)
      have hst : F m (C m (x + 1)) ((m + 1) / 2 - 1) = G m * 3 ^ (x + 1) := by
        have hc : C m (x + 1) = (C m x + (2 * (G m * 3 ^ x) - 1)) + 1 := by
          rw [C_succ]; omega
        rw [hc, F, hlast]
        have h3 : G m * 3 ^ (x + 1) = 3 * (G m * 3 ^ x) := by ring
        rw [h3]
        generalize G m * 3 ^ x = E at *
        unfold back
        split_ifs <;> omega
      exact ⟨hst, phase_from_start m hm (x + 1) hst⟩

lemma T_eq' (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    T (m + k - 1) k = F m (k - 1) ((m + 1) / 2 - 1) + 1 := by
  have := T_eq m (k - 1) hm
  have h1 : m + (k - 1) = m + k - 1 := by omega
  have h2 : k - 1 + 1 = k := by omega
  rw [h1, h2] at this
  exact this

lemma C_ge (m : ℕ) : ∀ x, x ≤ C m x
  | 0 => by simp
  | x + 1 => by
      rw [C_succ]
      have := C_ge m x
      have := E_pos m x
      omega

theorem main_proof : type_of% @OMA.S_oeis_a330155.main := by
  intro m hm
  have key : ∀ k, 1 ≤ k → T (m + k - 1) k = S m k := by
    intro k hk
    rw [T_eq' m k hm hk]
    unfold S
    by_cases hkz : k ≤ z m
    · rw [if_pos hkz, phase0 m hm (k - 1) (by omega)]
      omega
    · rw [if_neg hkz]
      have hne : ({x : ℕ | k ≤ C m x} : Set ℕ).Nonempty := ⟨k, C_ge m k⟩
      have hy : k ≤ C m (y m k) := Nat.sInf_mem hne
      have hy0 : y m k ≠ 0 := by
        intro h0
        rw [h0, C_zero] at hy
        exact hkz hy
      obtain ⟨x, hx⟩ : ∃ x, y m k = x + 1 := ⟨y m k - 1, by omega⟩
      have hlow : ¬ k ≤ C m x := by
        intro h
        have : y m k ≤ x := Nat.sInf_le h
        omega
      rw [hx] at hy ⊢
      rw [C_succ] at hy ⊢
      rw [D_succ]
      have hph := (phase m hm x).2 (k - 1 - C m x) (by omega)
      have hk1 : C m x + (k - 1 - C m x) = k - 1 := by omega
      rw [hk1] at hph
      rw [hph]
      generalize G m * 3 ^ x = E at *
      split_ifs <;> omega
  refine ⟨?_, ?_, key⟩
  · intro k hk1 hk2
    rw [T_eq' m k hm hk1, phase0 m hm (k - 1) (by omega)]
    omega
  · intro x
    rcases x with _ | x
    · have hz : 1 ≤ z m := by unfold z; omega
      rw [C_zero, T_eq' m (z m) hm hz, phase0 m hm (z m - 1) (by omega)]
      omega
    · have hE := E_pos m x
      have hC : 1 ≤ C m (x + 1) := by rw [C_succ]; omega
      rw [T_eq' m _ hm hC]
      have hc : C m (x + 1) - 1 = C m x + (2 * (G m * 3 ^ x) - 1) := by rw [C_succ]; omega
      rw [hc, (phase m hm x).2 _ (by omega)]
      rw [if_neg (by omega)]
      omega

end OMA.Aux_oeis_a330155

open OMA.S_oeis_a330155 in
theorem OMA.solution : type_of% @OMA.S_oeis_a330155.main :=
  OMA.Aux_oeis_a330155.main_proof
