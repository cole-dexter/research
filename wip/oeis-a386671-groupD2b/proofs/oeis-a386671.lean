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

theorem gD2b_isUnit {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : k ≠ 0) (y : ZMod (p ^ k))
    (hy : (ZMod.castHom (dvd_pow_self p hk) (ZMod p)) y ≠ 0) : IsUnit y := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hy
  rw [← ZMod.natCast_zmod_val y, ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  exact hy ((ZMod.natCast_eq_zero_iff _ _).mpr hd)

theorem gD2b_pp (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) (hodd : Odd (p ^ k)) [NeZero (p ^ k)] :
    (Finset.univ.filter (fun x : ZMod (p ^ k) => x ^ 2 = -1)).card ≤ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) ((Nat.even_pow' hk).mpr even_two)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  by_cases h : ∃ r : ZMod (p ^ k), r ^ 2 = -1
  · obtain ⟨r, hr⟩ := h
    calc (Finset.univ.filter (fun x : ZMod (p ^ k) => x ^ 2 = -1)).card
        ≤ ({r, -r} : Finset (ZMod (p ^ k))).card := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_filter] at hx
          have hx2 := hx.2
          set ψ := ZMod.castHom (dvd_pow_self p hk) (ZMod p) with hψ
          have hprod : (x - r) * (x + r) = 0 := by
            have : (x - r) * (x + r) = x ^ 2 - r ^ 2 := by ring
            rw [this, hx2, hr, sub_self]
          have hψx : ψ x ≠ 0 := by
            intro h0
            have := congrArg ψ hx2
            rw [map_pow, h0, map_neg, map_one] at this
            simp at this
          have hsum : ψ (x - r) + ψ (x + r) = 2 * ψ x := by
            rw [map_sub, map_add]; ring
          by_cases hpl : ψ (x + r) = 0
          · have hmi : ψ (x - r) ≠ 0 := by
              intro hm
              rw [hm, hpl, add_zero] at hsum
              exact mul_ne_zero h2 hψx hsum.symm
            have hu := gD2b_isUnit hp hk _ hmi
            have : x + r = 0 := by
              exact hu.mul_right_eq_zero.mp hprod
            simp only [Finset.mem_insert, Finset.mem_singleton]
            right; exact eq_neg_of_add_eq_zero_left this
          · have hu := gD2b_isUnit hp hk _ hpl
            have : x - r = 0 := by
              exact hu.mul_left_eq_zero.mp hprod
            simp only [Finset.mem_insert, Finset.mem_singleton]
            left; exact sub_eq_zero.mp this
      _ ≤ 2 := Finset.card_le_two
  · push Not at h
    rw [Finset.card_eq_zero.mpr]
    · omega
    · exact Finset.filter_false_of_mem (fun x _ => h x)

theorem gD2b_ncard (n : ℕ) (hn0 : n ≠ 0) (hn : Odd n) :
    Nat.card {x : ZMod n // x ^ 2 = -1} ≤ 2 ^ n.primeFactors.card := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    have : NeZero (p ^ k) := ⟨hn0⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.primeFactors_prime_pow hk.ne' hp,
      Finset.card_singleton, pow_one]
    exact gD2b_pp p k hp hk.ne' hn
  | zero => exact absurd rfl hn0
  | one =>
    have : Subsingleton (ZMod 1) := inferInstance
    have : Nat.card {x : ZMod 1 // x ^ 2 = -1} ≤ 1 := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    simpa using this
  | coprime a b ha hb hab iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have : NeZero a := ⟨ha0⟩
    have : NeZero b := ⟨hb0⟩
    have hoa : Odd a := (Nat.odd_mul.mp hn).1
    have hob : Odd b := (Nat.odd_mul.mp hn).2
    have e := ZMod.chineseRemainder hab
    have hinj : Nat.card {x : ZMod (a * b) // x ^ 2 = -1} ≤
        Nat.card ({u : ZMod a // u ^ 2 = -1} × {v : ZMod b // v ^ 2 = -1}) := by
      refine Nat.card_le_card_of_injective
        (fun x => (⟨(e x.1).1, ?_⟩, ⟨(e x.1).2, ?_⟩)) ?_
      · have := congrArg Prod.fst (congrArg e x.2)
        rw [map_pow, map_neg, map_one] at this
        simpa using this
      · have := congrArg Prod.snd (congrArg e x.2)
        rw [map_pow, map_neg, map_one] at this
        simpa using this
      · intro x y hxy
        simp only [Prod.mk.injEq, Subtype.mk.injEq] at hxy
        exact Subtype.ext (e.injective (Prod.ext hxy.1 hxy.2))
    rw [Nat.card_prod] at hinj
    rw [Nat.Coprime.primeFactors_mul hab, Finset.card_union_of_disjoint hab.disjoint_primeFactors,
      pow_add]
    exact hinj.trans (Nat.mul_le_mul (iha ha0 hoa) (ihb hb0 hob))

/-- D2: modulo an odd `n`, `-1` has at most `2 ^ ω(n)` square roots. -/
lemma card_sqrt_neg_one_le (n : ℕ) [NeZero n] (hn : Odd n) :
    (Finset.univ.filter (fun x : ZMod n => x ^ 2 = -1)).card ≤ 2 ^ n.primeFactors.card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact gD2b_ncard n (NeZero.ne n) hn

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
