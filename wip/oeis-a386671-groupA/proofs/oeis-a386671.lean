import OMAStatements.S_oeis_a386671

namespace OMA.S_oeis_a386671

/-! ## Basic facts about one segment (group 0) -/

/-- Helper: squares modulo 4 and parity. -/
lemma gA_sq4 (x : ℤ) : (x ^ 2 % 4 = 0 ∧ x % 2 = 0) ∨ (x ^ 2 % 4 = 1 ∧ x % 2 = 1) := by
  have h : x ^ 2 % 4 = (x % 4) * (x % 4) % 4 := by rw [pow_two, Int.mul_emod]
  have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases this with h4 | h4 | h4 | h4 <;> rw [h4] at h <;> norm_num at h <;> omega

/-- Helper: the legs are not both even. -/
lemma gA_not_both_even {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) : ¬ (v.1 % 2 = 0 ∧ v.2 % 2 = 0) := by
  rintro ⟨h1, h2⟩
  obtain ⟨-, -, -, hg⟩ := h
  have d1 : (2 : ℤ) ∣ v.1 := Int.dvd_of_emod_eq_zero h1
  have d2 : (2 : ℤ) ∣ v.2 := Int.dvd_of_emod_eq_zero h2
  have := Int.dvd_coe_gcd d1 d2
  rw [hg] at this
  norm_num at this

/-- Helper: parity facts for a segment. -/
lemma gA_parity {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) :
    (v.1 + v.2) % 2 = 1 ∧ (k : ℤ) % 2 = 1 := by
  have hne := gA_not_both_even h
  obtain ⟨he, -, -, -⟩ := h
  have e : (v.1 ^ 2 + v.2 ^ 2) % 4 = ((k : ℤ) ^ 2) % 4 := by rw [he]
  rcases gA_sq4 v.1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases gA_sq4 v.2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    rcases gA_sq4 (k : ℤ) with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> omega

/-- The two legs of a segment have opposite parity. -/
lemma seg_odd_add {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) : Odd (v.1 + v.2) := by
  exact Int.odd_iff.mpr (gA_parity h).1

/-- The length of a segment is odd. -/
lemma seg_k_odd {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) : Odd k := by
  have := (gA_parity h).2
  exact Nat.odd_iff.mpr (by omega)

/-- Every prime factor of the length is coprime to the second leg. -/
lemma seg_coprime_snd {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) : IsCoprime v.2 ((k : ℤ) ^ 2) := by
  obtain ⟨he, -, -, hg⟩ := h
  have hc : IsCoprime v.2 v.1 := Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hg)
  have hc2 : IsCoprime v.2 (v.1 ^ 2) := hc.pow_right
  have := hc2.add_mul_left_right v.2
  have e2 : (k : ℤ) ^ 2 = v.1 ^ 2 + v.2 * v.2 := by rw [← he]; ring
  rw [e2]
  exact this

/-! ## Group A: every prime factor is 1 mod 4 -/

lemma groupA {k : ℕ} (hk : IsTerm k) : ∀ p : ℕ, p.Prime → p ∣ k → p % 4 = 1 := by
  intro p hp hpk
  obtain ⟨l, hl⟩ := hk
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil l hl.1
  have hs : IsSeg k v := hl.2.1 v hv
  have hko : Odd k := seg_k_odd hs
  have hcop := seg_coprime_snd hs
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hko) (even_iff_two_dvd.mpr hpk)
  have hpk2 : (p : ℤ) ∣ (k : ℤ) ^ 2 := by
    exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpk) _ |>.trans (by rw [pow_two])
  have hb : ((v.2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have : IsUnit (p : ℤ) := hcop.isUnit_of_dvd' h0 hpk2
    rw [Int.isUnit_iff] at this
    have := hp.two_le
    omega
  have hk0 : ((k : ℤ) : ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd_natCast.mpr hpk
  have he : ((v.1 : ℤ) : ZMod p) ^ 2 + ((v.2 : ℤ) : ZMod p) ^ 2 = 0 := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) hs.1
    simp only [Int.cast_add, Int.cast_pow] at this
    rw [this, hk0]
    ring
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨((v.1 : ℤ) : ZMod p) * (((v.2 : ℤ) : ZMod p))⁻¹, ?_⟩
    have h1 : ((v.1 : ℤ) : ZMod p) ^ 2 = -(((v.2 : ℤ) : ZMod p) ^ 2) := by
      linear_combination he
    have hbb : ((v.2 : ℤ) : ZMod p) * (((v.2 : ℤ) : ZMod p))⁻¹ = 1 := mul_inv_cancel₀ hb
    calc (-1 : ZMod p) = -(((v.2 : ℤ) : ZMod p) * (((v.2 : ℤ) : ZMod p))⁻¹) ^ 2 := by
          rw [hbb]; ring
      _ = ((v.1 : ℤ) : ZMod p) ^ 2 * ((((v.2 : ℤ) : ZMod p))⁻¹) ^ 2 := by rw [h1]; ring
      _ = _ := by ring
  have h3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  have := hp.eq_one_or_self_of_dvd 2
  rcases Nat.Prime.eq_two_or_odd hp with h | h
  · exact absurd h hp2
  · omega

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
