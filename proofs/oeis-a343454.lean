import OMAStatements.S_oeis_a343454

namespace OMA.P_oeis_a343454

open OMA.S_oeis_a343454 Polynomial


noncomputable def fs : Fin 3 → Polynomial ℤ :=
  ![X, C 9 * X ^ 2 + C 2 * X + C 6, C 9 * X ^ 2 + C (-2) * X + C (-6)]

lemma sopfr_three_mul (p : ℕ) (hp : p.Prime) (_h3 : p ≠ 3) : sopfr (3 * p) = p + 3 := by
  unfold sopfr
  rw [Nat.factorization_mul (by norm_num) hp.ne_zero, Nat.Prime.factorization (Nat.prime_three),
    hp.factorization, Finsupp.sum_add_index' (by simp) (by intros; ring)]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  ring

lemma part1 (p : ℕ) (hp : Special p) : IsTerm (3 * p) := by
  obtain ⟨hp, h1, h2⟩ := hp
  have h3 : p ≠ 3 := by
    rintro rfl; norm_num at h1
  unfold IsTerm
  rw [sopfr_three_mul p hp h3]
  refine ⟨?_, ?_⟩
  · convert h1 using 1; ring
  · convert h2 using 1
    rw [show (3 * p) ^ 2 = 9 * p ^ 2 by ring]; omega

lemma no_root_sq (q : ℚ) : 9 * q ^ 2 + (-2) * q + (-6) ≠ 0 := by
  intro h
  have h55 : IsSquare (55 : ℚ) := ⟨9 * q - 1, by nlinarith⟩
  rw [Rat.isSquare_iff] at h55
  obtain ⟨⟨r, hr⟩, -⟩ := h55
  have hr' : (55 : ℤ) = r * r := by simpa using hr
  rcases le_or_gt r 7 with h7 | h7 <;> rcases le_or_gt (-7) r with h8 | h8 <;> nlinarith

lemma coeff2 (a b c : ℤ) : (C a * X ^ 2 + C b * X + C c : Polynomial ℤ).coeff 2 = a := by
  rw [coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; simp

lemma coeff1 (a b c : ℤ) : (C a * X ^ 2 + C b * X + C c : Polynomial ℤ).coeff 1 = b := by
  rw [coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; simp

lemma prim (a b c : ℤ) (h : IsCoprime a b) : (C a * X ^ 2 + C b * X + C c).IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have ha := hr 2
  have hb := hr 1
  rw [coeff2] at ha; rw [coeff1] at hb
  obtain ⟨u, v, huv⟩ := h
  exact isUnit_of_dvd_one (by
    rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right ha u) (dvd_mul_of_dvd_right hb v))

lemma irr_quad (b c : ℤ) (hb : IsCoprime (9 : ℤ) b)
    (hroot : ∀ q : ℚ, 9 * q ^ 2 + (b : ℚ) * q + (c : ℚ) ≠ 0) :
    Irreducible (C 9 * X ^ 2 + C b * X + C c : Polynomial ℤ) := by
  rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast (prim 9 b c hb)]
  have hm : (C 9 * X ^ 2 + C b * X + C c : Polynomial ℤ).map (Int.castRingHom ℚ) =
      C 9 * X ^ 2 + C (b : ℚ) * X + C (c : ℚ) := by
    rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    simp
  rw [hm]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_quadratic (by norm_num)]; simp
  · intro x hx
    apply hroot x
    simpa [IsRoot] using hx

lemma fs_irr (i : Fin 3) : Irreducible (fs i) ∧ 0 < (fs i).leadingCoeff := by
  fin_cases i
  · exact ⟨irreducible_X, by simp [fs]⟩
  · refine ⟨irr_quad 2 6 ?_ ?_, ?_⟩
    · exact ⟨1, -4, by norm_num⟩
    · intro q; push_cast; nlinarith [sq_nonneg (3 * q + 1 / 3)]
    · show 0 < (C 9 * X ^ 2 + C 2 * X + C 6 : Polynomial ℤ).leadingCoeff
      rw [leadingCoeff_quadratic (by norm_num)]; norm_num
  · refine ⟨irr_quad (-2) (-6) ?_ ?_, ?_⟩
    · exact ⟨1, 4, by norm_num⟩
    · intro q; have := no_root_sq q; push_cast; exact this
    · show 0 < (C 9 * X ^ 2 + C (-2) * X + C (-6) : Polynomial ℤ).leadingCoeff
      rw [leadingCoeff_quadratic (by norm_num)]; norm_num

lemma fs_eval (m : ℤ) : (fs 0).eval m = m ∧ (fs 1).eval m = 9 * m ^ 2 + 2 * m + 6 ∧
    (fs 2).eval m = 9 * m ^ 2 - 2 * m - 6 := by
  simp [fs]; ring

lemma fs_nofix (p : ℕ) (hp : p.Prime) : ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (fs i).eval m := by
  by_cases h17 : p = 17
  · refine ⟨2, ?_⟩
    rw [Fin.prod_univ_three]
    obtain ⟨e0, e1, e2⟩ := fs_eval 2
    rw [e0, e1, e2, h17]; norm_num
  · refine ⟨1, ?_⟩
    rw [Fin.prod_univ_three]
    obtain ⟨e0, e1, e2⟩ := fs_eval 1
    rw [e0, e1, e2]
    norm_num
    intro hd
    have : p ∣ 17 := by exact_mod_cast hd
    exact h17 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 this)

lemma part2 (hH : HypothesisH) : Set.Infinite {k : ℕ | ∃ p : ℕ, Special p ∧ k = 3 * p} := by
  have hinf := hH 3 fs fs_irr fs_nofix
  have hsub : {m : ℕ | ∀ i, 0 < (fs i).eval (m : ℤ) ∧ ((fs i).eval (m : ℤ)).natAbs.Prime} ⊆
      {m : ℕ | Special m} := by
    intro m hm
    obtain ⟨e0, e1, e2⟩ := fs_eval (m : ℤ)
    have h0 := hm 0
    have h1 := hm 1
    have h2 := hm 2
    rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
    have hpos := h2.1
    have hA : 2 * m ≤ 9 * m ^ 2 := by
      have : (2 * m : ℤ) ≤ 9 * m ^ 2 := by nlinarith
      exact_mod_cast this
    have hB : 6 ≤ 9 * m ^ 2 - 2 * m := by
      have : ((9 * m ^ 2 - 2 * m : ℕ) : ℤ) = 9 * (m : ℤ) ^ 2 - 2 * m := by
        push_cast [Nat.cast_sub hA]; ring
      have : (6 : ℤ) ≤ ((9 * m ^ 2 - 2 * m : ℕ) : ℤ) := by rw [this]; linarith
      exact_mod_cast this
    have key : (9 * (m : ℤ) ^ 2 - 2 * m - 6) = ((9 * m ^ 2 - 2 * m - 6 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hA, Nat.cast_sub hB]; ring
    have key1 : (9 * (m : ℤ) ^ 2 + 2 * m + 6) = ((9 * m ^ 2 + 2 * m + 6 : ℕ) : ℤ) := by
      push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · simpa using h0.2
    · rw [key1, Int.natAbs_natCast] at h1; exact h1.2
    · rw [key, Int.natAbs_natCast] at h2; exact h2.2
  have hS : Set.Infinite {m : ℕ | Special m} := hinf.mono hsub
  have himg := hS.image (f := fun m => 3 * m) (fun a _ b _ h => by simpa using h)
  refine himg.mono ?_
  rintro k ⟨p, hp, rfl⟩
  exact ⟨p, hp, rfl⟩

end OMA.P_oeis_a343454

open OMA.S_oeis_a343454 OMA.P_oeis_a343454 in
theorem OMA.solution : type_of% @OMA.S_oeis_a343454.main :=
  ⟨part1, part2⟩
