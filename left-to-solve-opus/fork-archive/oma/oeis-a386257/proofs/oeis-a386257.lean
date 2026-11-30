import OMAStatements.S_oeis_a386257

open Polynomial

namespace OMA.Aux386257

noncomputable def P0 : ℤ[X] := C 2 * X + C 1
noncomputable def P1 : ℤ[X] := C 21 * X ^ 2 + C 16 * X + C (-22)

theorem P0_natDegree : P0.natDegree = 1 := by
  unfold P0; exact natDegree_linear (by norm_num)

theorem P1_natDegree : P1.natDegree = 2 := by
  unfold P1; exact natDegree_quadratic (by norm_num)

theorem P0_lc : P0.leadingCoeff = 2 := by
  unfold P0; exact leadingCoeff_linear (by norm_num)

theorem P1_lc : P1.leadingCoeff = 21 := by
  unfold P1; exact leadingCoeff_quadratic (by norm_num)

theorem P0_eval (m : ℤ) : P0.eval m = 2 * m + 1 := by simp [P0]

theorem P1_eval (m : ℤ) : P1.eval m = 21 * m ^ 2 + 16 * m - 22 := by simp [P1]; ring

theorem const_dvd {f u v : ℤ[X]} (huv : f = u * v) (hu : u.natDegree = 0) (k : ℕ) :
    u.coeff 0 ∣ f.coeff k := by
  have hu' := eq_C_of_natDegree_eq_zero hu
  exact ⟨v.coeff k, by rw [huv]; nth_rewrite 1 [hu']; rw [coeff_C_mul]⟩

theorem const_unit {u : ℤ[X]} (hu : u.natDegree = 0) (h1 : u.coeff 0 ∣ 1) : IsUnit u := by
  rw [eq_C_of_natDegree_eq_zero hu]
  exact Polynomial.isUnit_C.mpr (isUnit_of_dvd_one h1)

theorem P0_irred : Irreducible P0 := by
  refine ⟨?_, ?_⟩
  · intro hu
    have := natDegree_eq_zero_of_isUnit hu
    rw [P0_natDegree] at this
    omega
  · intro g h hgh
    have hP0 : P0 ≠ 0 := by intro h0; have := P0_natDegree; rw [h0] at this; simp at this
    have hg0 : g ≠ 0 := by rintro rfl; simp at hgh; exact hP0 hgh
    have hh0 : h ≠ 0 := by rintro rfl; simp at hgh; exact hP0 hgh
    have hdeg : g.natDegree + h.natDegree = 1 := by
      rw [← natDegree_mul hg0 hh0, ← hgh, P0_natDegree]
    have hc0 : P0.coeff 0 = 1 := by simp [P0]
    rcases Nat.eq_zero_or_pos g.natDegree with hg | hg
    · left
      exact const_unit hg (by have := const_dvd hgh hg 0; rwa [hc0] at this)
    · right
      have hh : h.natDegree = 0 := by omega
      exact const_unit hh (by have := const_dvd (f := P0) (u := h) (v := g) (by rw [hgh, mul_comm]) hh 0; rwa [hc0] at this)

theorem no_sq_2104 (z : ℤ) (hz : z ^ 2 = 2104) : False := by
  have h1 : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
  rcases le_or_gt (|z|) 45 with h | h
  · nlinarith [abs_nonneg z]
  · have : (46 : ℤ) ≤ |z| := by omega
    nlinarith [abs_nonneg z]

theorem P1_irred : Irreducible P1 := by
  refine ⟨?_, ?_⟩
  · intro hu
    have := natDegree_eq_zero_of_isUnit hu
    rw [P1_natDegree] at this
    omega
  · intro g h hgh
    have hP1 : P1 ≠ 0 := by intro h0; have := P1_natDegree; rw [h0] at this; simp at this
    have hg0 : g ≠ 0 := by rintro rfl; simp at hgh; exact hP1 hgh
    have hh0 : h ≠ 0 := by rintro rfl; simp at hgh; exact hP1 hgh
    have hdeg : g.natDegree + h.natDegree = 2 := by
      rw [← natDegree_mul hg0 hh0, ← hgh, P1_natDegree]
    have hc0 : P1.coeff 0 = -22 := by simp [P1]
    have hc2 : P1.coeff 2 = 21 := by simp [P1, coeff_X]
    have hc1 : P1.coeff 1 = 16 := by simp [P1, coeff_X]
    have cu : ∀ u v : ℤ[X], P1 = u * v → u.natDegree = 0 → IsUnit u := by
      intro u v huv hu
      apply const_unit hu
      have d0 := const_dvd huv hu 0
      have d2 := const_dvd huv hu 2
      rw [hc0] at d0
      rw [hc2] at d2
      have := dvd_add d0 d2
      norm_num at this
      exact this
    by_cases hg : g.natDegree = 0
    · exact Or.inl (cu g h hgh hg)
    by_cases hh : h.natDegree = 0
    · exact Or.inr (cu h g (by rw [hgh, mul_comm]) hh)
    exfalso
    have hg1 : g.natDegree ≤ 1 := by omega
    have hh1 : h.natDegree ≤ 1 := by omega
    have eg := eq_X_add_C_of_natDegree_le_one hg1
    have eh := eq_X_add_C_of_natDegree_le_one hh1
    set a := g.coeff 1
    set b := g.coeff 0
    set c := h.coeff 1
    set d := h.coeff 0
    have hprod : P1 = C (a * c) * X ^ 2 + C (a * d + b * c) * X + C (b * d) := by
      rw [hgh, eg, eh]
      simp only [map_mul, map_add]
      ring
    have qc : ∀ k : ℕ, P1.coeff k = (C (a * c) * X ^ 2 + C (a * d + b * c) * X + C (b * d)).coeff k :=
      fun k => by rw [← hprod]
    have e2 : a * c = 21 := by
      have := qc 2
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
      norm_num at this
      linarith
    have e1 : a * d + b * c = 16 := by
      have := qc 1
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
      norm_num at this
      linarith
    have e0 : b * d = -22 := by
      have := qc 0
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
      norm_num at this
      linarith
    have hz : (a * d - b * c) ^ 2 = 2104 := by
      have : (a * d - b * c) ^ 2 = (a * d + b * c) ^ 2 - 4 * (a * c) * (b * d) := by ring
      rw [this, e1, e2, e0]
      norm_num
    exact no_sq_2104 _ hz

end OMA.Aux386257

open Polynomial OMA.S_oeis_a386257 OMA.Aux386257 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386257.main := by
  refine ⟨?_, ?_⟩
  · intro H
    let f : Fin 2 → ℤ[X] := fun i => if i = 0 then P0 else P1
    have hf0 : f 0 = P0 := rfl
    have hf1 : f 1 = P1 := rfl
    have h1 : ∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff := by
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, hf0, P0_lc]; exact ⟨P0_irred, by norm_num⟩
      · simp only [Fin.mk_one, hf1, P1_lc]; exact ⟨P1_irred, by norm_num⟩
    have h2 : ∀ ℓ : ℕ, ℓ.Prime → ∃ m : ℤ, ¬ (ℓ : ℤ) ∣ ∏ i, (f i).eval m := by
      intro ℓ hℓ
      by_cases h : ℓ = 2 ∨ ℓ = 11
      · refine ⟨1, ?_⟩
        rw [Fin.prod_univ_two, hf0, hf1, P0_eval, P1_eval]
        rcases h with rfl | rfl <;> norm_num
      · refine ⟨0, ?_⟩
        rw [Fin.prod_univ_two, hf0, hf1, P0_eval, P1_eval]
        norm_num
        intro hd
        have hd' : ℓ ∣ 22 := by exact_mod_cast hd
        have h22 : ℓ ∣ 2 * 11 := hd'
        rcases (Nat.Prime.dvd_mul hℓ).mp h22 with h' | h'
        · exact h (Or.inl ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h'))
        · exact h (Or.inr ((Nat.prime_dvd_prime_iff_eq hℓ (by norm_num)).mp h'))
    have hS := H 2 f h1 h2
    set S := {m : ℕ | ∀ i, 0 < (f i).eval (m : ℤ) ∧ ((f i).eval (m : ℤ)).natAbs.Prime}
    let g : ℕ → ℕ × ℕ := fun m => (2 * m + 1, ((P1.eval (m : ℤ))).natAbs)
    have hinj : Set.InjOn g S := by
      intro x _ y _ hxy
      have := congrArg Prod.fst hxy
      simp [g] at this
      omega
    apply Set.Infinite.mono _ (hS.image hinj)
    rintro _ ⟨m, hm, rfl⟩
    have hm0 := hm 0
    have hm1 := hm 1
    rw [hf0, P0_eval] at hm0
    rw [hf1] at hm1
    obtain ⟨hpos1, hpr1⟩ := hm1
    refine ⟨?_, hpr1, ?_⟩
    · have : (2 * (m : ℤ) + 1).natAbs = 2 * m + 1 := by omega
      rw [this] at hm0
      exact hm0.2
    · show 4 * ((P1.eval (m : ℤ)).natAbs : ℤ) = 21 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 - 10 * ((2 * m + 1 : ℕ) : ℤ) - 99
      rw [Int.natAbs_of_nonneg hpos1.le, P1_eval]
      push_cast
      ring
  · intro p q hp hq hrel
    have hq0 : (0 : ℤ) ≤ q := by positivity
    have hp2 : p ≠ 2 := by
      rintro rfl
      norm_num at hrel
      omega
    obtain ⟨k, rfl⟩ : Odd p := hp.odd_of_ne_two hp2
    have hqk : (q : ℤ) = 21 * (k : ℤ) ^ 2 + 16 * k - 22 := by
      push_cast at hrel
      nlinarith
    have hp5 : 2 * k + 1 ≠ 5 := by
      intro h5
      have hk : k = 2 := by omega
      subst hk
      have : q = 94 := by norm_num at hqk; omega
      subst this
      norm_num at hq
    have hq5 : q ≠ 5 := by
      rintro rfl
      push_cast at hqk
      have : k ≤ 1 := by nlinarith
      interval_cases k <;> norm_num at hqk
    have hpq : 2 * k + 1 ≠ q := by
      intro hpq
      have : ((2 * k + 1 : ℕ) : ℤ) = q := by exact_mod_cast hpq
      push_cast at this
      have : k ≤ 1 := by nlinarith
      interval_cases k <;> omega
    have h5 : Nat.Prime 5 := by norm_num
    have hne0 : (5 : ℕ) ≠ 0 := by norm_num
    have hfac : (5 * (2 * k + 1) * q).factorization =
        Finsupp.single 5 1 + Finsupp.single (2 * k + 1) 1 + Finsupp.single q 1 := by
      rw [Nat.factorization_mul (by positivity) hq.ne_zero,
        Nat.factorization_mul hne0 hp.ne_zero, h5.factorization, hp.factorization, hq.factorization]
    have hpf : (5 * (2 * k + 1) * q).primeFactors = {5, 2 * k + 1, q} := by
      rw [Nat.primeFactors_mul (by positivity) hq.ne_zero, Nat.primeFactors_mul hne0 hp.ne_zero,
        h5.primeFactors, hp.primeFactors, hq.primeFactors]
      ext x; simp
    have hsum : sumSqPrimeFactors (5 * (2 * k + 1) * q) = 25 + (2 * k + 1) ^ 2 + q ^ 2 := by
      unfold sumSqPrimeFactors
      rw [hpf, Finset.sum_insert (by simp [Ne.symm hp5, Ne.symm hq5]),
        Finset.sum_insert (by simp [hpq]), Finset.sum_singleton, hfac]
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      simp [hp5, hq5, hpq, Ne.symm hp5, Ne.symm hq5, Ne.symm hpq]
      ring
    refine ⟨Nat.one_le_iff_ne_zero.mpr (by have := hq.ne_zero; positivity), ?_⟩
    rw [hsum]
    refine ⟨q + 5 * k + 2, ?_⟩
    have : ((5 * (2 * k + 1) * q + (25 + (2 * k + 1) ^ 2 + q ^ 2) : ℕ) : ℤ) =
        (((q + 5 * k + 2) * (q + 5 * k + 2) : ℕ) : ℤ) := by
      push_cast
      rw [hqk]
      ring
    exact_mod_cast this

-- The statement statements/oeis-a386257.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
