import OMAStatements.S_oeis_a177431

namespace OMA.Aux_oeis_a177431

open PowerSeries OMA.S_oeis_a177431

theorem coeffN (b : ℕ → ℚ) (N : ℕ) : coeff N (expLog b) =
    ∑ d ∈ Finset.range (N + 1), coeff d (exp ℚ) •
      coeff N ((mk fun n => if n = 0 then (0 : ℚ) else b n / n) ^ d) := by
  have hc : constantCoeff (mk fun n => if n = 0 then (0 : ℚ) else b n / n) = 0 := by
    simp [← coeff_zero_eq_constantCoeff_apply]
  rw [expLog, coeff_subst' (HasSubst.of_constantCoeff_zero' hc),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (N + 1)) fun d => Not.imp_symm fun h => by
      simp only [Finset.coe_range, Set.mem_Iio, not_lt] at h
      have hX : X ∣ (mk fun n => if n = 0 then (0 : ℚ) else b n / n) := X_dvd_iff.2 hc
      simp [X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd hX d) N (by omega)]]

theorem coeff1 (b : ℕ → ℚ) : coeff 1 (expLog b) = b 1 := by
  rw [coeffN]
  simp [Finset.sum_range_succ, pow_succ, Nat.factorial]

theorem coeff2 (b : ℕ → ℚ) : coeff 2 (expLog b) = b 1 ^ 2 / 2 + b 2 / 2 := by
  rw [coeffN]
  simp [Finset.sum_range_succ, pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ, Nat.factorial]
  ring

theorem coeff3 (b : ℕ → ℚ) : coeff 3 (expLog b) = b 1 ^ 3 / 6 + b 1 * b 2 / 2 + b 3 / 3 := by
  rw [coeffN]
  simp [Finset.sum_range_succ, pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ, Nat.factorial]
  ring

theorem coeff4 (b : ℕ → ℚ) : coeff 4 (expLog b) =
    b 1 ^ 4 / 24 + b 1 ^ 2 * b 2 / 4 + b 1 * b 3 / 3 + b 2 ^ 2 / 8 + b 4 / 4 := by
  rw [coeffN]
  simp [Finset.sum_range_succ, pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ, Nat.factorial]
  ring

theorem a0 : a 0 = 0 := by rw [a]

theorem a1 : a 1 = 1 := by
  rw [a.eq_2, a0]
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨by norm_num, 1, ?_⟩
    rw [coeff1]; simp
  · apply le_csInf ⟨1, by refine ⟨by norm_num, 1, ?_⟩; rw [coeff1]; simp⟩
    intro m hm
    exact hm.1

theorem a2 : a 2 = 3 := by
  rw [a.eq_2, a1]
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨by norm_num, 5, ?_⟩
    rw [coeff2]; simp [a1]; norm_num
  · apply le_csInf ⟨3, by refine ⟨by norm_num, 5, ?_⟩; rw [coeff2]; simp [a1]; norm_num⟩
    rintro m ⟨hm, z, hz⟩
    by_contra hlt
    have hm2 : m = 2 := by omega
    subst hm2
    rw [coeff2] at hz
    simp [a1] at hz
    norm_num at hz
    have h5 : (5 : ℚ) = 2 * z := by linarith
    have h5' : (5 : ℤ) = 2 * z := by exact_mod_cast h5
    omega

theorem a3 : a 3 = 4 := by
  rw [a.eq_2, a2]
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨by norm_num, 10, ?_⟩
    rw [coeff3]; simp [a1, a2]; norm_num
  · apply le_csInf ⟨4, by refine ⟨by norm_num, 10, ?_⟩; rw [coeff3]; simp [a1, a2]; norm_num⟩
    rintro m ⟨hm, -⟩
    exact hm

theorem a4 : a 4 = 5 := by
  rw [a.eq_2, a3]
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨by norm_num, 24, ?_⟩
    rw [coeff4]; simp [a1, a2, a3]; norm_num
  · apply le_csInf ⟨5, by refine ⟨by norm_num, 24, ?_⟩; rw [coeff4]; simp [a1, a2, a3]; norm_num⟩
    rintro m ⟨hm, -⟩
    exact hm

end OMA.Aux_oeis_a177431

open OMA.Aux_oeis_a177431 in
open OMA.S_oeis_a177431 in
theorem OMA.solution : type_of% @OMA.S_oeis_a177431.main := by
  intro m hm
  rcases lt_or_ge m 0 with hneg | hnn
  · exfalso
    obtain ⟨z, hz⟩ := hm 2
    rw [coeff2] at hz
    simp only [a1, a2, Nat.cast_one, one_zpow, Nat.cast_ofNat] at hz
    have hp : (0 : ℚ) < 3 ^ m := zpow_pos (by norm_num) m
    have hl : (3 : ℚ) ^ m < 1 := zpow_lt_one_of_neg₀ (by norm_num) hneg
    have hz0 : (0 : ℚ) < z := by nlinarith
    have hz1 : (z : ℚ) < 1 := by nlinarith
    have : (0 : ℤ) < z := by exact_mod_cast hz0
    have : z < (1 : ℤ) := by exact_mod_cast hz1
    omega
  · refine ⟨hnn, ?_⟩
    obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hnn
    rcases Nat.even_or_odd t with he | ⟨s, hs⟩
    · exact (Int.even_coe_nat t).2 he
    · exfalso
      obtain ⟨z, hz⟩ := hm 4
      rw [coeff4] at hz
      simp only [a1, a2, a3, a4, zpow_natCast, Nat.cast_one, one_pow, Nat.cast_ofNat] at hz
      have hq : ((1 + 6 * 3 ^ t + 8 * 4 ^ t + 3 * (3 ^ t) ^ 2 + 6 * 5 ^ t : ℤ) : ℚ) =
          ((24 * z : ℤ) : ℚ) := by
        push_cast; linarith
      have hzz := congrArg (Int.cast : ℤ → ZMod 8) (Int.cast_inj.1 hq)
      push_cast at hzz
      have h3 : (3 : ZMod 8) ^ t = 3 := by
        rw [hs, pow_succ, pow_mul, show (3 : ZMod 8) ^ 2 = 1 from by decide, one_pow, one_mul]
      have h5 : (5 : ZMod 8) ^ t = 5 := by
        rw [hs, pow_succ, pow_mul, show (5 : ZMod 8) ^ 2 = 1 from by decide, one_pow, one_mul]
      rw [h3, h5, show (8 : ZMod 8) = 0 from by decide, show (24 : ZMod 8) = 0 from by decide,
        zero_mul, zero_mul, add_zero] at hzz
      exact absurd hzz (by decide)

-- The statement statements/oeis-a177431.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
