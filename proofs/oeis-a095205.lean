import OMAStatements.S_oeis_a095205

namespace OMA.P_oeis_a095205

open OMA.S_oeis_a095205

theorem freq_append (l : List ℕ) (k i : ℕ) :
    freq (l ++ [k]) i = freq l i + (decDigits k).count i := by
  simp [freq, List.flatMap_append, List.count_append]

theorem decDigits_lt (k : ℕ) : ∀ x ∈ decDigits k, x < 10 := by
  intro x hx
  unfold decDigits at hx
  split_ifs at hx with h
  · simp at hx; omega
  · exact Nat.digits_lt_base (by norm_num) hx

theorem len_decDigits (k : ℕ) (hk : k < 10 ^ 10) : (decDigits k).length ≤ 10 := by
  unfold decDigits
  split_ifs with h
  · simp
  · exact (Nat.digits_length_le_iff (by norm_num) k).2 hk

theorem sum_count (L : List ℕ) (h : ∀ x ∈ L, x < 10) :
    ∑ i ∈ Finset.range 10, L.count i = L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx : x < 10 := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    simp only [List.count_cons, Finset.sum_add_distrib, this, List.length_cons]
    simp [beq_iff_eq, hx]

theorem nodup_of_allowed (l : List ℕ) (k : ℕ) (h1 : Allowed l) (h2 : Allowed (l ++ [k]))
    (hk : k < 10 ^ 10) : (decDigits k).Nodup := by
  rw [List.nodup_iff_count_le_one]
  by_contra hc
  push Not at hc
  obtain ⟨x, hx⟩ := hc
  have hxmem : x ∈ decDigits k := List.count_pos_iff.1 (by omega)
  have hx10 : x < 10 := decDigits_lt k x hxmem
  set D : ℕ → ℕ := fun i => (decDigits k).count i with hD
  have hlow : ∀ y ∈ Finset.range 10, 1 + (if y = x then 1 else 0) ≤ D y := by
    intro y hy
    rw [Finset.mem_range] at hy
    rcases lt_trichotomy y x with hyx | hyx | hyx
    · have a1 := (h2 y x hyx (by omega)).1
      have a2 := (h1 y x hyx (by omega)).2
      rw [freq_append, freq_append] at a1
      simp only [hD]
      rw [if_neg (by omega)]
      omega
    · subst hyx
      rw [if_pos rfl]
      simp only [hD]
      omega
    · have a1 := (h2 x y hyx (by omega)).2
      have a2 := (h1 x y hyx (by omega)).1
      rw [freq_append, freq_append] at a1
      simp only [hD]
      rw [if_neg (by omega)]
      omega
  have hsum := Finset.sum_le_sum hlow
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range 10) x (fun _ => 1)] at hsum
  simp only [Finset.mem_range, hx10, if_true, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one] at hsum
  have hs : ∑ i ∈ Finset.range 10, D i = (decDigits k).length := sum_count _ (decDigits_lt k)
  have hl := len_decDigits k hk
  omega

theorem decDigits_13 : decDigits 13 = [3, 1] := by norm_num [decDigits]

theorem decDigits_P : decDigits 1023456789 = [9, 8, 7, 6, 5, 4, 3, 2, 0, 1] := by
  norm_num [decDigits]

theorem not13 (l : List ℕ) (h1 : Allowed l) : ¬ Allowed (l ++ [13]) := by
  intro h2
  have a1 := (h2 2 3 (by norm_num) (by norm_num)).1
  have a2 := (h2 1 9 (by norm_num) (by norm_num)).2
  have b1 := (h1 3 9 (by norm_num) (by norm_num)).1
  have b2 := (h1 1 2 (by norm_num) (by norm_num)).1
  rw [freq_append, freq_append, decDigits_13] at a1 a2
  simp at a1 a2
  omega

theorem countP (i : ℕ) (hi : i ≤ 9) : (decDigits 1023456789).count i = 1 := by
  rw [decDigits_P]
  interval_cases i <;> rfl

theorem allowedP (l : List ℕ) (h : Allowed l) : Allowed (l ++ [1023456789]) := by
  intro i j hij hj
  rw [freq_append, freq_append, countP i (by omega), countP j hj]
  have := h i j hij hj
  omega

theorem allowed_nil : Allowed [] := by
  intro i j _ _
  simp [freq]

theorem terms_succ (n : ℕ) : terms (n + 1) = terms n ++ [a n] := rfl

theorem mem_terms (n x : ℕ) : x ∈ terms n ↔ ∃ i < n, a i = x := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms_succ, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨n, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact Or.inl ⟨i, h, rfl⟩
      · subst h; exact Or.inr rfl

theorem next_spec (l : List ℕ) (h : ∃ k, Admissible l k) :
    Admissible l (next l) ∧ ∀ k, Admissible l k → next l ≤ k := by
  classical
  unfold next
  rw [dif_pos h]
  exact ⟨Nat.find_spec h, fun k hk => Nat.find_min' h hk⟩

theorem next_none (l : List ℕ) (h : ¬ ∃ k, Admissible l k) : next l = 0 := by
  classical
  unfold next
  rw [dif_neg h]

theorem step (n : ℕ) (hP : 1023456789 ∉ terms n) :
    Allowed (terms n) ∧ Admissible (terms n) (a n) ∧ a n ≤ 1023456789 := by
  induction n with
  | zero =>
    have hal : Allowed (terms 0) := allowed_nil
    have h : ∃ k, Admissible (terms 0) k := ⟨_, hP, allowedP _ hal⟩
    exact ⟨hal, (next_spec _ h).1, (next_spec _ h).2 _ ⟨hP, allowedP _ hal⟩⟩
  | succ n ih =>
    have hP' : 1023456789 ∉ terms n := by
      intro hm; apply hP; rw [terms_succ]; exact List.mem_append_left _ hm
    have hal : Allowed (terms (n + 1)) := by
      rw [terms_succ]; exact (ih hP').2.1.2
    have h : ∃ k, Admissible (terms (n + 1)) k := ⟨_, hP, allowedP _ hal⟩
    exact ⟨hal, (next_spec _ h).1, (next_spec _ h).2 _ ⟨hP, allowedP _ hal⟩⟩

theorem card_d : d = ((Finset.range (10 ^ 10)).filter (fun k => (decDigits k).Nodup)).card := by
  have hiff : ∀ k, (decDigits k).Nodup ↔
      k ∈ (Finset.range (10 ^ 10)).filter (fun k => (decDigits k).Nodup) := by
    intro k
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    have hsub : (decDigits k).toFinset ⊆ Finset.range 10 := by
      intro x hx
      rw [List.mem_toFinset] at hx
      exact Finset.mem_range.2 (decDigits_lt k x hx)
    have hlen : (decDigits k).length ≤ 10 := by
      rw [← List.toFinset_card_of_nodup h]
      simpa using Finset.card_le_card hsub
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hd : decDigits k = Nat.digits 10 k := by simp [decDigits, hk]
      rw [hd] at hlen
      exact (Nat.digits_length_le_iff (by norm_num) k).1 hlen
  unfold d
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_finsetCard]

end OMA.P_oeis_a095205

open OMA.S_oeis_a095205 in
theorem OMA.solution : type_of% @OMA.S_oeis_a095205.main := by
  open OMA.P_oeis_a095205 in
  refine ⟨?_, ?_⟩
  · by_contra hne
    push Not at hne
    have hnot : ∀ n, 1023456789 ∉ terms n := by
      intro n hm
      obtain ⟨i, _, hi⟩ := (mem_terms n _).1 hm
      exact hne i hi
    have hlt : ∀ n, a n < 1023456789 := fun n =>
      lt_of_le_of_ne (step n (hnot n)).2.2 (hne n)
    have hinj : Set.InjOn a (Finset.range (1023456789 + 1) : Set ℕ) := by
      intro i _ j _ hij
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with h | h
      · exact (step j (hnot j)).2.1.1 ((mem_terms j _).2 ⟨i, h, hij⟩)
      · exact (step i (hnot i)).2.1.1 ((mem_terms i _).2 ⟨j, h, hij.symm⟩)
    have := Finset.card_le_card_of_injOn a (t := Finset.range 1023456789)
      (fun n _ => Finset.mem_range.2 (hlt n)) hinj
    simp at this
  · intro m hm
    have hex : ∃ k, Admissible (terms m) k := by
      by_contra hno
      have := next_none _ hno
      unfold a at hm
      omega
    have hPm : 1023456789 ∉ terms m := by
      have := (next_spec _ hex).1.1
      unfold a at hm
      rwa [hm] at this
    have hnot : ∀ i ≤ m, 1023456789 ∉ terms i := by
      intro i hi hmem
      obtain ⟨j, hj, hj'⟩ := (mem_terms i _).1 hmem
      exact hPm ((mem_terms m _).2 ⟨j, by omega, hj'⟩)
    set S := (Finset.range (10 ^ 10)).filter (fun k => (decDigits k).Nodup) with hS
    have hinj : Set.InjOn a (Finset.range (m + 1) : Set ℕ) := by
      intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with h | h
      · exact (step j (hnot j (by omega))).2.1.1 ((mem_terms j _).2 ⟨i, h, hij⟩)
      · exact (step i (hnot i (by omega))).2.1.1 ((mem_terms i _).2 ⟨j, h, hij.symm⟩)
    have hmaps : Set.MapsTo a (Finset.range (m + 1) : Set ℕ) (S.erase 13 : Set ℕ) := by
      intro i hi
      simp only [Finset.coe_range, Set.mem_Iio] at hi
      obtain ⟨hal, hadm, hle⟩ := step i (hnot i (by omega))
      have hlt : a i < 10 ^ 10 := by
        have : (1023456789 : ℕ) < 10 ^ 10 := by norm_num
        omega
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, hS,
        Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨hlt, nodup_of_allowed _ _ hal hadm.2 hlt⟩, ?_⟩
      intro h13
      rw [h13] at hadm
      exact not13 _ hal hadm.2
    have hcard := Finset.card_le_card_of_injOn a hmaps hinj
    have h13 : 13 ∈ S := by
      rw [hS, Finset.mem_filter, Finset.mem_range, decDigits_13]
      norm_num
    rw [Finset.card_range, Finset.card_erase_of_mem h13] at hcard
    rw [card_d, ← hS]
    have : 1 ≤ S.card := Finset.card_pos.2 ⟨13, h13⟩
    omega

-- The statement statements/oeis-a095205.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
