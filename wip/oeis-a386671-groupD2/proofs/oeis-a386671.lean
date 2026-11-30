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
theorem gD2_unit {p e : ℕ} (hp : p.Prime) (he : 0 < e) (z : ZMod (p ^ e))
    (hz : ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) z ≠ 0) : IsUnit z := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hd
  apply hz
  rw [ZMod.castHom_apply, ← ZMod.natCast_zmod_val z, ZMod.cast_natCast (dvd_pow_self p he.ne')]
  exact (ZMod.natCast_eq_zero_iff _ _).2 hd

theorem gD2_key {p e : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (he : 0 < e) (x y : ZMod (p ^ e))
    (hx : x ^ 2 = -1) (hy : y ^ 2 = -1) : x = y ∨ x = -y := by
  have : Fact p.Prime := ⟨hp⟩
  set f := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) with hf
  have hfx : (f x) ^ 2 = -1 := by rw [← map_pow, hx, map_neg, map_one]
  have h0 : (x - y) * (x + y) = 0 := by
    have : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
    rw [this, hx, hy, sub_self]
  by_cases hxy : f (x - y) = 0
  · have hpl : f (x + y) ≠ 0 := by
      intro hs
      have h2x : (2 : ZMod p) * f x = 0 := by
        have : (2 : ZMod p) * f x = f (x - y) + f (x + y) := by
          rw [map_sub, map_add]; ring
        rw [this, hxy, hs, add_zero]
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h
        have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
        rw [ZMod.natCast_eq_zero_iff] at this
        exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
      have hfx0 : f x = 0 := (mul_eq_zero.1 h2x).resolve_left h2ne
      rw [hfx0] at hfx
      have : (0 : ZMod p) = -1 := by simpa using hfx
      exact one_ne_zero (neg_eq_zero.1 this.symm)
    have hu := gD2_unit hp he (x + y) hpl
    left
    have : x - y = 0 := by
      have := congrArg (· * hu.unit⁻¹.val) h0
      simpa [mul_assoc] using this
    exact sub_eq_zero.1 this
  · have hu := gD2_unit hp he (x - y) hxy
    right
    have : x + y = 0 := by
      have := congrArg (fun t => hu.unit⁻¹.val * t) h0
      simpa [← mul_assoc] using this
    exact eq_neg_of_add_eq_zero_left this

theorem gD2_pp (p e : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (he : 0 < e) :
    Nat.card {x : ZMod (p ^ e) // x ^ 2 = -1} ≤ 2 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases hne : ∃ x0 : ZMod (p ^ e), x0 ^ 2 = -1
  · obtain ⟨x0, hx0⟩ := hne
    calc (Finset.univ.filter fun x : ZMod (p ^ e) => x ^ 2 = -1).card
        ≤ ({x0, -x0} : Finset (ZMod (p ^ e))).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rcases gD2_key hp h2 he x x0 hx hx0 with h | h <;> simp [h]
      _ ≤ 2 := Finset.card_le_two
  · push Not at hne
    have : (Finset.univ.filter fun x : ZMod (p ^ e) => x ^ 2 = -1) = ∅ := by
      ext x; simp [hne x]
    rw [this]; simp

theorem gD2_mul (a b : ℕ) (ha : 1 < a) (hb : 1 < b) (h : a.Coprime b) :
    Nat.card {x : ZMod (a * b) // x ^ 2 = -1} ≤
      Nat.card {x : ZMod a // x ^ 2 = -1} * Nat.card {x : ZMod b // x ^ 2 = -1} := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  rw [← Nat.card_prod]
  let e := ZMod.chineseRemainder h
  refine Nat.card_le_card_of_injective
    (fun x => (⟨(e x.1).1, ?_⟩, ⟨(e x.1).2, ?_⟩)) ?_
  · have := congrArg Prod.fst (congrArg e x.2)
    simpa [map_pow, map_neg, map_one, Prod.pow_fst] using this
  · have := congrArg Prod.snd (congrArg e x.2)
    simpa [map_pow, map_neg, map_one, Prod.pow_snd] using this
  · intro x y hxy
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at hxy
    apply Subtype.ext
    apply e.injective
    exact Prod.ext hxy.1 hxy.2

theorem gD2_main : ∀ n : ℕ, Odd n → Nat.card {x : ZMod n // x ^ 2 = -1} ≤ 2 ^ ArithmeticFunction.cardDistinctFactors n := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hodd
    have hp' : p.Prime := hp
    have h2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hodd) ((Nat.even_pow' hk.ne').2 even_two)
    rw [ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp' hk.ne', pow_one]
    exact gD2_pp p k hp' h2 hk
  | zero => intro h; exact absurd h (by decide)
  | one =>
    intro _
    rw [ArithmeticFunction.cardDistinctFactors_one, pow_zero]
    calc Nat.card {x : ZMod 1 // x ^ 2 = -1} ≤ Nat.card (ZMod 1) := Finite.card_subtype_le _
      _ = 1 := Nat.card_zmod 1
  | coprime a b ha hb hab iha ihb =>
    intro hodd
    have hoa : Odd a := (Nat.odd_mul.1 hodd).1
    have hob : Odd b := (Nat.odd_mul.1 hodd).2
    rw [ArithmeticFunction.cardDistinctFactors_mul hab, pow_add]
    exact (gD2_mul a b ha hb hab).trans (Nat.mul_le_mul (iha hoa) (ihb hob))

lemma card_sqrt_neg_one_le (n : ℕ) [NeZero n] (hn : Odd n) :
    (Finset.univ.filter (fun x : ZMod n => x ^ 2 = -1)).card ≤ 2 ^ n.primeFactors.card := by
  have h := gD2_main n hn
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have hw : ArithmeticFunction.cardDistinctFactors n = n.primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
  rw [hw] at h
  exact h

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
