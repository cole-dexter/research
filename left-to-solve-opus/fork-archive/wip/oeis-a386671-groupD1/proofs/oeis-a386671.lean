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

/-- D1 helper: the second leg is a unit modulo `k ^ 2`. -/
lemma gD1_mul_inv {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) :
    (v.2 : ZMod (k ^ 2)) * (v.2 : ZMod (k ^ 2))⁻¹ = 1 := by
  obtain ⟨u, w, huw⟩ := seg_coprime_snd h
  have hk : (((k : ℤ) ^ 2 : ℤ) : ZMod (k ^ 2)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact dvd_rfl
  have h1 : (u : ZMod (k ^ 2)) * (v.2 : ZMod (k ^ 2)) = 1 := by
    have := congrArg (fun x : ℤ => (x : ZMod (k ^ 2))) huw
    simp only [Int.cast_add, Int.cast_mul, Int.cast_one] at this
    rw [hk, mul_zero, add_zero] at this
    exact this
  exact ZMod.mul_inv_of_unit _ ⟨Units.mkOfMulEqOne _ _ (by rw [mul_comm]; exact h1), rfl⟩

/-- D1 helper: the legs satisfy `a ^ 2 = - b ^ 2` modulo `k ^ 2`. -/
lemma gD1_sq {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) :
    (v.1 : ZMod (k ^ 2)) ^ 2 = -((v.2 : ZMod (k ^ 2)) ^ 2) := by
  have hk : (((k : ℤ) ^ 2 : ℤ) : ZMod (k ^ 2)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact dvd_rfl
  have := congrArg (fun x : ℤ => (x : ZMod (k ^ 2))) h.1
  simp only [Int.cast_add, Int.cast_pow] at this hk
  rw [hk] at this
  linear_combination this
/-- D1 helper: from mutual divisibility, equal absolute values. -/
lemma gD1_abs_eq {x y : ℤ} (h1 : x ∣ y) (h2 : y ∣ x) : |x| = |y| := by
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr h1) (Int.natAbs_dvd_natAbs.mpr h2)

/-- D1 helper: a multiple of `N` whose square is at most `N ^ 2` is `0` or `± N`. -/
lemma gD1_small {N d : ℤ} (hN : 0 < N) (hd : N ∣ d) (hsq : d ^ 2 ≤ N ^ 2) :
    d = 0 ∨ d = N ∨ d = -N := by
  obtain ⟨m, rfl⟩ := hd
  have hm : m ^ 2 ≤ 1 := by
    have : N ^ 2 * m ^ 2 ≤ N ^ 2 * 1 := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have hm' : -1 ≤ m ∧ m ≤ 1 := by constructor <;> nlinarith
  obtain ⟨h1, h2⟩ := hm'
  interval_cases m <;> simp

/-- D1 helper: the congruence case analysis on integers. -/
lemma gD1_core {k : ℕ} {v w : ℤ × ℤ} (hv : IsSeg k v) (hw : IsSeg k w) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (hdiv : ((k : ℤ) ^ 2) ∣ v.1 * w.2 - s * w.1 * v.2) : Congr v w := by
  obtain ⟨hv1, hva, hvb, hvg⟩ := hv
  obtain ⟨hw1, hwa, hwb, hwg⟩ := hw
  obtain ⟨a, b⟩ := v
  obtain ⟨c, d⟩ := w
  simp only at *
  have cab : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr hvg
  have ccd : IsCoprime c d := Int.isCoprime_iff_gcd_eq_one.mpr hwg
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hk0 : k ≠ 0 := by
    rintro rfl
    have : a ^ 2 = 0 := by
      have h00 : a ^ 2 + b ^ 2 = 0 := by simpa using hv1
      nlinarith [sq_nonneg a, sq_nonneg b]
    exact hva (pow_eq_zero_iff (by norm_num) |>.mp this)
  have hkpos : (0 : ℤ) < (k : ℤ) ^ 2 := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hk0) 2
  -- Lagrange identity
  have lag : (a * d - s * c * b) ^ 2 + (a * c + s * b * d) ^ 2 = ((k : ℤ) ^ 2) ^ 2 := by
    have e : (a * d - s * c * b) ^ 2 + (a * c + s * b * d) ^ 2
        = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) + (s ^ 2 - 1) * (b ^ 2 * c ^ 2 + b ^ 2 * d ^ 2) := by ring
    rw [e, hs2, hv1, hw1]; ring
  have hle : (a * d - s * c * b) ^ 2 ≤ ((k : ℤ) ^ 2) ^ 2 := by nlinarith [sq_nonneg (a * c + s * b * d)]
  rcases gD1_small hkpos hdiv hle with h0 | h0 | h0
  · -- a d = s c b
    left
    have e : a * d = s * c * b := by linarith
    have had : a ∣ c := by
      have : a ∣ c * b := ⟨s * d, by rcases hs with rfl | rfl <;> linarith⟩
      exact cab.dvd_of_dvd_mul_right this
    have hca : c ∣ a := by
      have : c ∣ a * d := ⟨s * b, by rw [e]; ring⟩
      exact ccd.dvd_of_dvd_mul_right this
    have h1 : |a| = |c| := gD1_abs_eq had hca
    refine ⟨h1, ?_⟩
    have : |a| * |d| = |c| * |b| := by
      have := congrArg abs e
      rw [abs_mul, abs_mul, abs_mul] at this
      have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
      rw [hs1, one_mul] at this; exact this
    rw [h1] at this
    have hc0 : |c| ≠ 0 := abs_ne_zero.mpr hwa
    have := mul_left_cancel₀ hc0 this
    exact this.symm
  all_goals
    right
    have e2 : (a * c + s * b * d) ^ 2 = 0 := by rw [h0] at lag; nlinarith
    have e : a * c = -(s * b * d) := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e2; linarith
    have had : a ∣ d := by
      have : a ∣ b * d := ⟨-(s * c), by rcases hs with rfl | rfl <;> linarith⟩
      exact cab.dvd_of_dvd_mul_left this
    have hda : d ∣ a := by
      have : d ∣ a * c := ⟨-(s * b), by rw [e]; ring⟩
      exact ccd.symm.dvd_of_dvd_mul_right this
    have h1 : |a| = |d| := gD1_abs_eq had hda
    refine ⟨h1, ?_⟩
    have : |a| * |c| = |b| * |d| := by
      have := congrArg abs e
      rw [abs_mul, abs_neg, abs_mul, abs_mul] at this
      have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
      rw [hs1, one_mul] at this; linarith
    rw [h1, mul_comm |b|] at this
    have hd0 : |d| ≠ 0 := abs_ne_zero.mpr hwb
    exact (mul_left_cancel₀ hd0 this).symm


/-- D0: the attached residue is a square root of `-1`. -/
lemma root_sq {k : ℕ} {v : ℤ × ℤ} (h : IsSeg k v) : root k v ^ 2 = -1 := by
  have hu := gD1_mul_inv h
  have hs := gD1_sq h
  unfold root
  rw [mul_pow, hs]
  have : (v.2 : ZMod (k ^ 2)) ^ 2 * ((v.2 : ZMod (k ^ 2))⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, hu, one_pow]
  linear_combination (-1 : ZMod (k ^ 2)) * this

/-- D1: segments whose residues agree up to sign are congruent. -/
lemma congr_of_root {k : ℕ} {v w : ℤ × ℤ} (hv : IsSeg k v) (hw : IsSeg k w)
    (h : root k v = root k w ∨ root k v = -root k w) : Congr v w := by
  have hu := gD1_mul_inv hv
  have hu' := gD1_mul_inv hw
  obtain ⟨s, hs, hsr⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ root k v = (s : ZMod (k ^ 2)) * root k w := by
    rcases h with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; simp⟩
  apply gD1_core hv hw s hs
  rw [show ((k : ℤ) ^ 2) = ((k ^ 2 : ℕ) : ℤ) by push_cast; ring,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  unfold root at hsr
  have e : (v.1 : ZMod (k ^ 2)) * (w.2 : ZMod (k ^ 2)) =
      (s : ZMod (k ^ 2)) * (w.1 : ZMod (k ^ 2)) * (v.2 : ZMod (k ^ 2)) := by
    calc (v.1 : ZMod (k ^ 2)) * (w.2 : ZMod (k ^ 2))
        = (v.1 * (v.2 : ZMod (k ^ 2))⁻¹) * (v.2 : ZMod (k ^ 2)) * (w.2 : ZMod (k ^ 2)) := by
          rw [mul_assoc (v.1 : ZMod (k ^ 2)), mul_comm ((v.2 : ZMod (k ^ 2))⁻¹), hu, mul_one]
      _ = (s : ZMod (k ^ 2)) * (w.1 * (w.2 : ZMod (k ^ 2))⁻¹) * (v.2 : ZMod (k ^ 2)) * (w.2 : ZMod (k ^ 2)) := by
          rw [hsr]
      _ = (s : ZMod (k ^ 2)) * (w.1 : ZMod (k ^ 2)) * (v.2 : ZMod (k ^ 2)) *
          ((w.2 : ZMod (k ^ 2)) * (w.2 : ZMod (k ^ 2))⁻¹) := by ring
      _ = _ := by rw [hu', mul_one]
  rw [e]; ring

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
