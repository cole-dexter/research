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

lemma gC_pair (s1 s2 x1 x2 y1 y2 k : ℤ) (hs : s1 ≠ 0 ∨ s2 ≠ 0)
    (hx : x1 ^ 2 + x2 ^ 2 = k ^ 2) (hy : y1 ^ 2 + y2 ^ 2 = k ^ 2)
    (hxs : (x1 + s1) ^ 2 + (x2 + s2) ^ 2 = k ^ 2) (hys : (y1 + s1) ^ 2 + (y2 + s2) ^ 2 = k ^ 2)
    (hxy : x1 ≠ y1 ∨ x2 ≠ y2) : x1 + y1 = -s1 ∧ x2 + y2 = -s2 := by
  have h1 : (x1 - y1) * s1 + (x2 - y2) * s2 = 0 := by
    have e : 2 * ((x1 - y1) * s1 + (x2 - y2) * s2) = 0 := by
      linear_combination hxs - hx - hys + hy
    omega
  have h2 : (x1 - y1) * (x1 + y1) + (x2 - y2) * (x2 + y2) = 0 := by
    linear_combination hx - hy
  have hc1 : (x1 - y1) * (s1 * (x2 + y2) - s2 * (x1 + y1)) = 0 := by
    linear_combination (x2 + y2) * h1 - s2 * h2
  have hc2 : (x2 - y2) * (s1 * (x2 + y2) - s2 * (x1 + y1)) = 0 := by
    linear_combination s1 * h2 - (x1 + y1) * h1
  have hc : s1 * (x2 + y2) - s2 * (x1 + y1) = 0 := by
    rcases hxy with h | h
    · exact (mul_eq_zero.1 hc1).resolve_left (sub_ne_zero.2 h)
    · exact (mul_eq_zero.1 hc2).resolve_left (sub_ne_zero.2 h)
  have hd : (x1 + y1) * s1 + (x2 + y2) * s2 + (s1 ^ 2 + s2 ^ 2) = 0 := by
    have e : 2 * ((x1 + y1) * s1 + (x2 + y2) * s2 + (s1 ^ 2 + s2 ^ 2)) = 0 := by
      linear_combination hxs - hx + hys - hy
    omega
  have hn : s1 ^ 2 + s2 ^ 2 ≠ 0 := by
    rcases hs with h | h
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg s2]
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg s1]
  have e1 : (s1 ^ 2 + s2 ^ 2) * (x1 + y1 + s1) = 0 := by
    linear_combination s1 * hd - s2 * hc
  have e2 : (s1 ^ 2 + s2 ^ 2) * (x2 + y2 + s2) = 0 := by
    linear_combination s2 * hd + s1 * hc
  constructor
  · have := (mul_eq_zero.1 e1).resolve_left hn; linarith
  · have := (mul_eq_zero.1 e2).resolve_left hn; linarith

lemma gC_congr_neg (v : ℤ × ℤ) : Congr v (-v.1, -v.2) := by
  left; simp [abs_neg]

lemma walk_ne_four {k : ℕ} {l : List (ℤ × ℤ)} (h : IsWalk k l) : l.length ≠ 4 := by
  intro hlen
  obtain ⟨_, hseg, hpw, hs1, hs2⟩ := h
  match l, hlen with
  | [v1, v2, v3, v4], _ =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs1 hs2
    simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
    obtain ⟨⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩ := hpw
    have g1 := (hseg v1 (by simp)).1
    have g2 := (hseg v2 (by simp)).1
    have g3 := (hseg v3 (by simp)).1
    have g4 := (hseg v4 (by simp)).1
    by_cases hs : v1.1 + v2.1 = 0 ∧ v1.2 + v2.2 = 0
    · apply n12
      have e1 : v2.1 = -v1.1 := by linarith [hs.1]
      have e2 : v2.2 = -v1.2 := by linarith [hs.2]
      left; rw [e1, e2, abs_neg, abs_neg]; exact ⟨rfl, rfl⟩
    · have hs' : v1.1 + v2.1 ≠ 0 ∨ v1.2 + v2.2 ≠ 0 := by
        by_contra hc; push Not at hc; exact hs hc
      by_cases heq : -v1.1 = v3.1 ∧ -v1.2 = v3.2
      · apply n13
        left; rw [← heq.1, ← heq.2, abs_neg, abs_neg]; exact ⟨rfl, rfl⟩
      · have hne : -v1.1 ≠ v3.1 ∨ -v1.2 ≠ v3.2 := by
          by_contra hc; push Not at hc; exact heq hc
        have key := gC_pair (v1.1 + v2.1) (v1.2 + v2.2) (-v1.1) (-v1.2) v3.1 v3.2 (k : ℤ) hs'
          (by linear_combination g1) g3 (by linear_combination g2)
          (by linear_combination g4 + (2 * v3.1 + v1.1 + v2.1 + v4.1) * hs1 * 0 +
            (v3.1 + v1.1 + v2.1 - v4.1) * hs1 + (v3.2 + v1.2 + v2.2 - v4.2) * hs2) hne
        apply n23
        have e1 : v3.1 = -v2.1 := by linarith [key.1]
        have e2 : v3.2 = -v2.2 := by linarith [key.2]
        left; rw [e1, e2, abs_neg, abs_neg]; exact ⟨rfl, rfl⟩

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

/-- D3: a walk of length `L` gives `2 L` distinct square roots of `-1` modulo `k ^ 2`. -/
lemma walk_two_mul_le {k : ℕ} {l : List (ℤ × ℤ)} (h : IsWalk k l) :
    2 * l.length ≤ 2 ^ k.primeFactors.card := by
  sorry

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
