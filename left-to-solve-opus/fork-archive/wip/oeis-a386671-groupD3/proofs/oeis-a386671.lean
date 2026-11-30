import OMAStatements.S_oeis_a386671

namespace OMA.S_oeis_a386671

/-! ## Basic facts about one segment (group 0) -/

/-- The two legs of a segment have opposite parity. -/
lemma seg_odd_add {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) : Odd (v.1 + v.2) := by
  sorry

/-- The length of a segment is odd. -/
lemma seg_k_odd {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) : Odd k := by
  sorry

/-- Every prime factor of the length is coprime to the second leg. -/
lemma seg_coprime_snd {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) : IsCoprime v.2 ((k : ℤ) ^ 2) := by
  sorry

/-! ## Group A: every prime factor is 1 mod 4 -/

lemma groupA {k : ℕ} (hk : IsTerm k) : ∀ p : ℕ, p.Prime → p ∣ k → p % 4 = 1 := by
  sorry

/-! ## Group B: a walk has even length -/

lemma walk_even {k : ℕ} {l : List (ℤ × ℤ)} (h : IsWalk k l) : Even l.length := by
  sorry

/-! ## Group C: a walk has length at least 6 -/

lemma walk_ne_two {k : ℕ} {l : List (ℤ × ℤ)} (h : IsWalk k l) : l.length ≠ 2 := by
  sorry

lemma walk_ne_four {k : ℕ} {l : List (ℤ × ℤ)} (h : IsWalk k l) : l.length ≠ 4 := by
  sorry

lemma walk_ge_six {k : ℕ} {l : List (ℤ × ℤ)} (h : IsWalk k l) : 6 ≤ l.length := by
  sorry

/-! ## Group D: at least four distinct prime factors -/

/-- The square root of `-1` modulo `k^2` attached to a segment `(a, b)`: `a / b`. -/
noncomputable def root (k : ℕ) (v : ℤ × ℤ) : ZMod (k ^ 2) :=
  (v.1 : ZMod (k ^ 2)) * (v.2 : ZMod (k ^ 2))⁻¹

/-- D0: the attached residue is a square root of `-1`. -/
lemma root_sq {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) : root k v ^ 2 = -1 := by
  sorry

/-- D1: segments whose residues agree up to sign are congruent. -/
lemma congr_of_root {k : ℕ} {v w : ℤ × ℤ} (hv : IsSeg k v) (hw : IsSeg k w)
    (h : root k v = root k w ∨ root k v = -root k w) : Congr v w := by
  sorry

/-- D2: modulo an odd `n`, `-1` has at most `2 ^ ω(n)` square roots. -/
lemma card_sqrt_neg_one_le (n : ℕ) [NeZero n] (hn : Odd n) :
    (Finset.univ.filter (fun x : ZMod n => x ^ 2 = -1)).card ≤ 2 ^ n.primeFactors.card := by
  sorry

/-- helper: congruence is symmetric. -/
lemma gD3_congr_symm {v w : ℤ × ℤ} (h : Congr v w) : Congr w v := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

lemma gD3_congr_refl (v : ℤ × ℤ) : Congr v v := Or.inl ⟨rfl, rfl⟩

lemma gD3_k_gt_one {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) : 1 < k := by
  obtain ⟨hs, h1, h2, -⟩ := h
  have p1 : 0 < v.1 ^ 2 := by positivity
  have p2 : 0 < v.2 ^ 2 := by positivity
  have : (1 : ℤ) < (k : ℤ) ^ 2 := by nlinarith
  by_contra hk
  have hk' : k ≤ 1 := by omega
  have : (k : ℤ) ≤ 1 := by exact_mod_cast hk'
  have : (0 : ℤ) ≤ k := by positivity
  nlinarith

/-- D3: a walk of length `L` gives `2 L` distinct square roots of `-1` modulo `k ^ 2`. -/
lemma walk_two_mul_le {k : ℕ} {l : List (ℤ × ℤ)} (h : IsWalk k l) :
    2 * l.length ≤ 2 ^ k.primeFactors.card := by
  obtain ⟨hne, hseg, hpw, -, -⟩ := h
  obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil l hne
  have hodd : Odd k := seg_k_odd (hseg v0 hv0)
  have hk1 : 1 < k := gD3_k_gt_one (hseg v0 hv0)
  have hk2odd : Odd (k ^ 2) := hodd.pow
  have hk2pos : 0 < k ^ 2 := by positivity
  have : NeZero (k ^ 2) := ⟨by omega⟩
  have hk2gt : 1 < k ^ 2 := by nlinarith
  have : Fact (1 < k ^ 2) := ⟨hk2gt⟩
  have hneg : (-1 : ZMod (k ^ 2)) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h2u : IsUnit (2 : ZMod (k ^ 2)) := by
    have hc : Nat.Coprime 2 (k ^ 2) := (Nat.coprime_two_left).2 hk2odd
    have hu := (ZMod.unitOfCoprime 2 hc).isUnit
    rw [ZMod.coe_unitOfCoprime] at hu
    exact_mod_cast hu
  have hdist : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ¬ Congr a b := by
    intro a ha b hb hab
    have : Std.Symm (fun v w : ℤ × ℤ => ¬ Congr v w) :=
      ⟨fun x y hxy hc => hxy (gD3_congr_symm hc)⟩
    exact List.Pairwise.forall hpw ha hb hab
  have hnodup : l.Nodup := by
    refine hpw.imp ?_
    intro a b hab heq
    exact hab (heq ▸ gD3_congr_refl a)
  set r := root k with hr
  have hinj : ∀ a ∈ l, ∀ b ∈ l, r a = r b → a = b := by
    intro a ha b hb hab
    by_contra hne'
    exact hdist a ha b hb hne' (congr_of_root (hseg a ha) (hseg b hb) (Or.inl hab))
  have hinj' : ∀ a ∈ l, ∀ b ∈ l, -r a = -r b → a = b := by
    intro a ha b hb hab
    exact hinj a ha b hb (neg_inj.mp hab)
  have hnz : ∀ a ∈ l, r a ≠ -r a := by
    intro a ha heq
    have h2 : (2 : ZMod (k ^ 2)) * r a = 0 := by rw [two_mul]; nth_rewrite 2 [heq]; ring
    have h0 : r a = 0 := (h2u.mul_right_eq_zero).mp h2
    have := root_sq (hseg a ha)
    rw [← hr, h0] at this
    exact hneg (by simpa using this.symm)
  have hdisj : ∀ a ∈ l, ∀ b ∈ l, r a ≠ -r b := by
    intro a ha b hb hab
    by_cases hab' : a = b
    · subst hab'; exact hnz a ha hab
    · exact hdist a ha b hb hab' (congr_of_root (hseg a ha) (hseg b hb) (Or.inr hab))
  have hlist : (l.map r ++ l.map (fun v => -r v)).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnodup.map_on hinj, hnodup.map_on hinj', ?_⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact hdisj a ha b hb hxy
  have hcard : (l.map r ++ l.map (fun v => -r v)).toFinset.card = 2 * l.length := by
    rw [List.toFinset_card_of_nodup hlist]; simp; ring
  have hsub : (l.map r ++ l.map (fun v => -r v)).toFinset ⊆
      Finset.univ.filter (fun x : ZMod (k ^ 2) => x ^ 2 = -1) := by
    intro x hx
    rw [List.mem_toFinset, List.mem_append] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with hx | hx
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact root_sq (hseg a ha)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      rw [neg_sq]; exact root_sq (hseg a ha)
  have hle := Finset.card_le_card hsub
  have hD2 := card_sqrt_neg_one_le (k ^ 2) hk2odd
  rw [Nat.primeFactors_pow k (by norm_num : (2 : ℕ) ≠ 0)] at hD2
  omega

lemma groupD {k : ℕ} (hk : IsTerm k) : 4 ≤ k.primeFactors.card := by
  obtain ⟨l, hl⟩ := hk
  have h1 := walk_two_mul_le hl
  have h2 := walk_ge_six hl
  by_contra hc
  have hc' : k.primeFactors.card ≤ 3 := by omega
  have : 2 ^ k.primeFactors.card ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hc'
  omega

end OMA.S_oeis_a386671

theorem OMA.solution : type_of% @OMA.S_oeis_a386671.main := by
  refine ⟨fun k hk => ⟨OMA.S_oeis_a386671.groupA hk, OMA.S_oeis_a386671.groupD hk⟩,
    fun k l hl => ⟨OMA.S_oeis_a386671.walk_even hl, OMA.S_oeis_a386671.walk_ge_six hl⟩⟩
