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
