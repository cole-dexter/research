import OMAStatements.S_oeis_a117972

/-!
# Proof for A117972

The coefficient of x^(2m) in ((sin x)/x)^2 is (-1)^m * 2^(2m+1)/(2m+2)!: in the Cauchy product
only even indices contribute, and the sum of the odd-index binomial coefficients of 2m+2 is
2^(2m+1). Hence the coefficient of x^(2n-2) in 1 - ((sin x)/x)^2 is (-1)^n 2^(2n-1)/(2n)!.
Writing (2n)! = 2^v * o with o odd, Legendre (v < 2n) gives that this fraction reduces to
(-1)^n 2^(2n-1-v)/o, with denominator o, while f(n) = (-1)^n (2n)!/2^(2n+1) reduces to
(-1)^n o/2^(2n+1-v), with numerator (-1)^n o.
-/

open OMA.S_oeis_a117972 PowerSeries

namespace OMA.A117972
lemma coeff_g (k : ℕ) : coeff k sinOverX =
    if Even k then (-1 : ℚ) ^ (k / 2) / ((k + 1).factorial : ℚ) else 0 := by
  rw [sinOverX, coeff_mk, sin, coeff_mk]
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h1 : ¬ Even (r + r + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨r, by ring⟩
    have h2 : (r + r + 1) / 2 = (r + r) / 2 := by omega
    simp [h1, h2]
  · have h1 : Even (2 * r + 1 + 1) := ⟨r + 1, by ring⟩
    have h2 : ¬ Even (2 * r + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨r, rfl⟩
    simp [h1, h2]

lemma odd_sum (m : ℕ) : (∑ k ∈ Finset.range (2 * m + 1),
    (if Even k then ((2 * m + 2).choose (k + 1) : ℚ) else 0)) = 2 ^ (2 * m + 1) := by
  set N := 2 * m + 2 with hN
  have hall : (∑ j ∈ Finset.range (N + 1), ((N.choose j : ℚ))) = 2 ^ N := by
    exact_mod_cast Nat.sum_range_choose N
  have halt : (∑ j ∈ Finset.range (N + 1), ((-1 : ℚ) ^ j * (N.choose j : ℚ))) = 0 := by
    have := Int.alternating_sum_range_choose (n := N)
    rw [if_neg (by omega)] at this
    exact_mod_cast this
  have key : (∑ j ∈ Finset.range (N + 1), ((1 - (-1 : ℚ) ^ j) * (N.choose j : ℚ))) = 2 ^ N := by
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hall, halt, sub_zero]
  rw [Finset.sum_range_succ', hN, Finset.sum_range_succ] at key
  have e : ∀ k, (if Even k then ((2 * m + 2).choose (k + 1) : ℚ) else 0) =
      (1 - (-1 : ℚ) ^ (k + 1)) * ((2 * m + 2).choose (k + 1) : ℚ) / 2 := by
    intro k
    rcases Nat.even_or_odd k with hk | hk
    · rw [if_pos hk, (hk.add_one).neg_one_pow]; ring
    · rw [if_neg (Nat.not_even_iff_odd.mpr hk), (hk.add_one).neg_one_pow]; ring
  rw [Finset.sum_congr rfl (fun k _ => e k), ← Finset.sum_div]
  have h3 : (1 - (-1 : ℚ) ^ (2 * m + 1 + 1)) = 0 := by
    rw [(show Even (2 * m + 1 + 1) from ⟨m + 1, by ring⟩).neg_one_pow]; ring
  rw [h3, pow_zero, sub_self, zero_mul, zero_mul, add_zero, add_zero] at key
  rw [key, pow_succ]
  ring

lemma coeff_sq (m : ℕ) : coeff (2 * m) (sinOverX ^ 2) =
    (-1 : ℚ) ^ m * 2 ^ (2 * m + 1) / ((2 * m + 2).factorial : ℚ) := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i sinOverX * coeff j sinOverX)]
  have hF : ((2 * m + 2).factorial : ℚ) ≠ 0 := by positivity
  have e : ∀ k ∈ Finset.range (2 * m).succ, coeff k sinOverX * coeff (2 * m - k) sinOverX =
      (-1 : ℚ) ^ m * (if Even k then ((2 * m + 2).choose (k + 1) : ℚ) else 0) /
        ((2 * m + 2).factorial : ℚ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [coeff_g, coeff_g]
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | hk2
    · have hev : Even (2 * m - (r + r)) := ⟨m - r, by omega⟩
      rw [if_pos ⟨r, rfl⟩, if_pos hev, if_pos ⟨r, rfl⟩]
      have hc := Nat.choose_mul_factorial_mul_factorial (n := 2 * m + 2) (k := r + r + 1)
        (by omega)
      have h4 : 2 * m + 2 - (r + r + 1) = 2 * m - (r + r) + 1 := by omega
      rw [h4] at hc
      have hc' : ((2 * m + 2).choose (r + r + 1) : ℚ) * ((r + r + 1).factorial : ℚ) *
          ((2 * m - (r + r) + 1).factorial : ℚ) = ((2 * m + 2).factorial : ℚ) := by
        exact_mod_cast hc
      have hp : (-1 : ℚ) ^ ((r + r) / 2) * (-1) ^ ((2 * m - (r + r)) / 2) = (-1) ^ m := by
        rw [← pow_add]; congr 1; omega
      have hA : ((r + r + 1).factorial : ℚ) ≠ 0 := by positivity
      have hB : ((2 * m - (r + r) + 1).factorial : ℚ) ≠ 0 := by positivity
      have hC : ((2 * m + 2).choose (r + r + 1) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega)).ne'
      rw [← hc', ← hp]
      field_simp
    · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hk2
      rw [if_neg hne, if_neg hne]
      simp
  rw [Finset.sum_congr rfl e, ← Finset.sum_div, ← Finset.mul_sum, odd_sum]

lemma main' (m : ℕ) (hm : 1 ≤ m) : ((coeff (2 * (m + 1) - 2) M).den : ℤ) = |a (m + 1)| := by
  have h2 : 2 * (m + 1) - 2 = 2 * m := by omega
  have hcM : coeff (2 * m) M = (-1 : ℚ) ^ (m + 1) * 2 ^ (2 * m + 1) /
      ((2 * m + 2).factorial : ℚ) := by
    rw [M, map_sub, coeff_sq, coeff_one, if_neg (by omega)]; ring
  rw [h2, hcM]
  have hF0 : (2 * m + 2).factorial ≠ 0 := Nat.factorial_ne_zero _
  obtain ⟨v, o, ho, hFo⟩ := Nat.exists_eq_two_pow_mul_odd hF0
  have hv : v < 2 * m + 2 := by
    have h1 : (v : ℕ∞) ≤ emultiplicity 2 (2 * m + 2).factorial :=
      le_emultiplicity_of_pow_dvd ⟨o, hFo⟩
    have h3 := Nat.emultiplicity_two_factorial_lt (n := 2 * m + 2) (by omega)
    exact_mod_cast lt_of_le_of_lt h1 h3
  have hopos : 0 < o := ho.pos
  have hcop : ∀ e : ℕ, Nat.Coprime (2 ^ e) o := fun e =>
    Nat.Coprime.pow_left e (Nat.coprime_two_left.mpr ho)
  have hFq : ((2 * m + 2).factorial : ℚ) = 2 ^ v * (o : ℚ) := by exact_mod_cast hFo
  -- the coefficient
  have hc : (-1 : ℚ) ^ (m + 1) * 2 ^ (2 * m + 1) / ((2 * m + 2).factorial : ℚ) =
      (((-1 : ℤ) ^ (m + 1) * 2 ^ (2 * m + 1 - v) : ℤ) : ℚ) / ((o : ℤ) : ℚ) := by
    rw [hFq]
    have hpow : (2 : ℚ) ^ (2 * m + 1) = 2 ^ (2 * m + 1 - v) * 2 ^ v := by
      rw [← pow_add]; congr 1; omega
    have ho' : (o : ℚ) ≠ 0 := by exact_mod_cast hopos.ne'
    push_cast
    rw [hpow]
    field_simp
  have hden : ((((-1 : ℤ) ^ (m + 1) * 2 ^ (2 * m + 1 - v) : ℤ) : ℚ) / ((o : ℤ) : ℚ)).den
      = (o : ℤ) := by
    apply Rat.den_div_eq_of_coprime (by exact_mod_cast hopos)
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    simpa using hcop (2 * m + 1 - v)
  -- the numerator
  have hf : f (m + 1) = (((-1 : ℤ) ^ (m + 1) * o : ℤ) : ℚ) / (((2 : ℤ) ^ (2 * m + 3 - v) : ℤ) : ℚ) := by
    rw [f, show 2 * (m + 1) = 2 * m + 2 by ring, hFq]
    have hpow : (2 : ℚ) ^ (2 * m + 2 + 1) = 2 ^ (2 * m + 3 - v) * 2 ^ v := by
      rw [← pow_add]; congr 1; omega
    push_cast
    rw [hpow]
    field_simp
  have hnum : (f (m + 1)).num = (-1 : ℤ) ^ (m + 1) * o := by
    rw [hf]
    apply Rat.num_div_eq_of_coprime (by positivity)
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    simpa using (hcop (2 * m + 3 - v)).symm
  rw [hc, hden, a, hnum, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  simp
end OMA.A117972

open OMA.S_oeis_a117972 in
theorem OMA.solution : type_of% @OMA.S_oeis_a117972.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact OMA.A117972.main' m (by omega)

-- The statement statements/oeis-a117972.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
