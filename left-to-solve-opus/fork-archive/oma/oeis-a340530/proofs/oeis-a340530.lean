import OMAStatements.S_oeis_a340530

namespace OMA.A340530Aux
open OMA.S_oeis_a340530 Finset

lemma count_mul_le {N : ℕ} (q : Nat.Partition N) (d : ℕ) : q.parts.count d * d ≤ N := by
  have h : Multiset.replicate (q.parts.count d) d ≤ q.parts :=
    Multiset.le_count_iff_replicate_le.mp le_rfl
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp h
  have := q.parts_sum
  rw [hu, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this
  omega

/-- removing / adding j copies of d -/
lemma card_filter_le_count {N d j : ℕ} (hd : 1 ≤ d) (hN : j * d ≤ N) :
    ((univ : Finset (Nat.Partition N)).filter (fun q => j ≤ q.parts.count d)).card
      = p (N - j * d) := by
  unfold p
  rw [← Finset.card_univ]
  refine Finset.card_bij' (fun q hq => (⟨q.parts - Multiset.replicate j d, ?_, ?_⟩ : Nat.Partition (N - j*d)))
    (fun r _ => (⟨r.parts + Multiset.replicate j d, ?_, ?_⟩ : Nat.Partition N)) ?_ ?_ ?_ ?_
  · intro i hi
    exact q.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)
  · have hle : Multiset.replicate j d ≤ q.parts :=
      Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hq).2
    have h2 := q.parts_sum
    rw [← Multiset.sub_add_cancel hle, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at h2
    omega
  · intro i hi
    rcases Multiset.mem_add.mp hi with h | h
    · exact r.parts_pos h
    · rw [Multiset.eq_of_mem_replicate h]; omega
  · rw [Multiset.sum_add, r.parts_sum, Multiset.sum_replicate, smul_eq_mul]; omega
  · intro q hq; exact Finset.mem_univ _
  · intro r _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.count_add,
      Multiset.count_replicate_self]
    omega
  · intro q hq
    have hle : Multiset.replicate j d ≤ q.parts :=
      Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hq).2
    apply Nat.Partition.ext
    simp [Multiset.sub_add_cancel hle]
  · intro r _
    apply Nat.Partition.ext
    simp

lemma count_eq_sum {c N : ℕ} (h : c ≤ N) :
    c = ∑ j ∈ Icc 1 N, (if j ≤ c then 1 else 0) := by
  rw [Finset.sum_boole, Nat.cast_id]
  have : (Icc 1 N).filter (fun j => j ≤ c) = Icc 1 c := by
    ext j; simp only [mem_filter, mem_Icc]; omega
  rw [this, Nat.card_Icc]; omega

lemma key {N d : ℕ} (hd : 1 ≤ d) :
    ∑ q : Nat.Partition N, q.parts.count d
      = ∑ j ∈ Icc 1 N, (if j * d ≤ N then p (N - j * d) else 0) := by
  have hc : ∀ q : Nat.Partition N, q.parts.count d ≤ N := fun q => by
    have := count_mul_le q d
    nlinarith
  calc ∑ q : Nat.Partition N, q.parts.count d
      = ∑ q : Nat.Partition N, ∑ j ∈ Icc 1 N, (if j ≤ q.parts.count d then 1 else 0) :=
        Finset.sum_congr rfl (fun q _ => count_eq_sum (hc q))
    _ = ∑ j ∈ Icc 1 N, ∑ q : Nat.Partition N, (if j ≤ q.parts.count d then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ j ∈ Icc 1 N, (if j * d ≤ N then p (N - j * d) else 0) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [Finset.sum_boole, Nat.cast_id]
        split_ifs with h
        · exact card_filter_le_count hd h
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro q _ hq
          have := count_mul_le q d
          have : j * d ≤ q.parts.count d * d := Nat.mul_le_mul_right d hq
          omega

lemma reindex {N d : ℕ} (hd : 1 ≤ d) :
    ∑ k ∈ range N, p k * (if d ∣ N - k then 1 else 0)
      = ∑ j ∈ Icc 1 N, (if j * d ≤ N then p (N - j * d) else 0) := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun k => (N - k) / d) (fun j => N - j * d) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_range, mem_Icc] at hk ⊢
    obtain ⟨hk1, m, hm⟩ := hk
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; omega
      · exact h
    have h2 : d * m ≤ N := hm ▸ Nat.sub_le N k
    have h3 : m ≤ d * m := Nat.le_mul_of_pos_left m hd
    rw [hm, Nat.mul_div_cancel_left _ (by omega), mul_comm m d]
    exact ⟨⟨hm1, by omega⟩, h2⟩
  · intro j hj
    simp only [mem_filter, mem_range, mem_Icc] at hj ⊢
    refine ⟨?_, ?_⟩
    · have : 1 ≤ j * d := Nat.mul_pos (by omega) (by omega)
      omega
    · rw [Nat.sub_sub_self hj.2]; exact Dvd.intro_left j rfl
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    obtain ⟨hk1, m, hm⟩ := hk
    rw [hm, Nat.mul_div_cancel_left _ (by omega), mul_comm m d, ← hm]
    omega
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj
    rw [Nat.sub_sub_self hj.2, Nat.mul_div_cancel _ (by omega)]
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    obtain ⟨hk1, m, hm⟩ := hk
    rw [hm, Nat.mul_div_cancel_left _ (by omega), mul_comm m d, ← hm]
    congr 1; omega

lemma count_divisors (d m : ℕ) (hm : m ≠ 0) :
    (Nat.divisors m).val.count d = if d ∣ m then 1 else 0 := by
  split_ifs with h
  · exact Multiset.count_eq_one_of_mem (Nat.divisors m).nodup (by simp [h, hm])
  · exact Multiset.count_eq_zero.mpr (by simp [h])

lemma multi (N : ℕ) :
    ∑ q : Nat.Partition N, q.parts = ∑ k ∈ range N, p k • (Nat.divisors (N - k)).val := by
  ext d
  rw [Multiset.count_sum', Multiset.count_sum']
  simp only [Multiset.count_nsmul]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro k hk
      simp
    · intro q _
      exact Multiset.count_eq_zero.mpr (fun h => (lt_irrefl 0 (q.parts_pos h)))
  · rw [key hd, ← reindex hd]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [count_divisors d _ (by simp at hk; omega)]

lemma list_range_sum {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ((List.range n).map g).sum = ∑ k ∈ range n, g k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

lemma sum_flatMap' {M : Type*} [AddCommMonoid M] (l : List ℕ) (h : ℕ → List M) :
    (l.flatMap h).sum = (l.map (fun a => (h a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

lemma rowsum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((rowA176206 n).map f).sum = ∑ k ∈ range n, p k • f (n - k) := by
  unfold rowA176206
  rw [List.map_flatMap, sum_flatMap', ← list_range_sum]
  congr 1
  simp [List.map_replicate, List.sum_replicate]

lemma tele {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∑ k ∈ range n, p k • ∑ i ∈ Icc 1 (n - k), g i
      = ∑ N ∈ Icc 1 n, ∑ k ∈ range N, p k • g (N - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    have h1 : ∀ k ∈ range (n + 1), p k • ∑ i ∈ Icc 1 (n + 1 - k), g i
        = p k • ∑ i ∈ Icc 1 (n - k), g i + p k • g (n + 1 - k) := by
      intro k hk
      have hk' : k ≤ n := by simp at hk; omega
      rw [show n + 1 - k = (n - k) + 1 by omega, Finset.sum_Icc_succ_top (by omega), smul_add]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, sum_range_succ (fun k => p k • ∑ i ∈ Icc 1 (n - k), g i)]
    simp

end OMA.A340530Aux

open OMA.S_oeis_a340530 OMA.A340530Aux Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a340530.main := by
  intro n _
  have hmult : ((rowA176206 n).map divisorsUpTo).sum = allParts n := by
    rw [rowsum, allParts]
    unfold divisorsUpTo
    rw [tele (fun i => (Nat.divisors i).val) n]
    refine Finset.sum_congr rfl (fun N _ => (multi N).symm)
  refine ⟨?_, hmult⟩
  unfold row
  rw [rowsum, A284870]
  unfold A006218
  rw [tele (fun i => (Nat.divisors i).card) n]
  refine Finset.sum_congr rfl (fun N _ => ?_)
  have := congrArg Multiset.card (multi N)
  rw [Multiset.card_sum, Multiset.card_sum] at this
  rw [this]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Multiset.card_nsmul, smul_eq_mul, Finset.card_def]


-- The statement statements/oeis-a340530.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
