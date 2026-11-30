import OMAStatements.S_oeis_a341322

namespace OMA.A341322Aux

theorem key (p q r : ℕ) (hp : 0 < p) (hpq : p < q) (hqr : q < r)
    (h : (p * r) % (p + r) = q) : p ≤ (r - p) ^ 2 + 2 * (r - p) := by
  have hdm := Nat.div_add_mod (p * r) (p + r)
  rw [h] at hdm
  set m := p * r / (p + r)
  obtain ⟨g, rfl⟩ : ∃ g, r = p + g := ⟨r - p, by omega⟩
  obtain ⟨g1, rfl⟩ : ∃ g1, q = p + g1 := ⟨q - p, by omega⟩
  have hg : p + g - p = g := by omega
  rw [hg]
  have hg1 : 0 < g1 := by omega
  have hg1g : g1 < g := by omega
  -- integer form
  have e : ((p : ℤ) + (p + g)) * m + (p + g1) = p * (p + g) := by exact_mod_cast (by linarith : (p + (p + g)) * m + (p + g1) = p * (p + g))
  set t : ℤ := (p : ℤ) - m
  have et : t * (2 * p + g) = (p : ℤ) ^ 2 + p + g1 := by simp only [t]; nlinarith
  set j : ℤ := (p : ℤ) + 1 - 2 * t
  have ej : (p : ℤ) * (g - 2 * j) = j * g - g + 2 * g1 := by simp only [j]; nlinarith
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have hg1z : (0 : ℤ) < g1 := by exact_mod_cast hg1
  have hgg : (g1 : ℤ) < g := by exact_mod_cast hg1g
  have goal : (p : ℤ) ≤ (g : ℤ) ^ 2 + 2 * g := by
    rcases le_or_gt j 0 with hj | hj
    · exfalso
      have : (p : ℤ) * g + g - 2 * g1 = j * (2 * p + g) := by linarith
      nlinarith
    · rcases le_or_gt (g - 2 * j : ℤ) 0 with hk | hk
      · exfalso; nlinarith
      · nlinarith
  exact_mod_cast goal

theorem eventually_bound (C : ℝ) : ∃ N : ℝ, ∀ x : ℝ, N ≤ x → 16 * C ^ 2 * Real.log x ^ 4 < x := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 4)).def (c := 1 / (16 * C ^ 2 + 1)) (by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨max N 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have := hN x (le_trans (le_max_left _ _) hx)
  simp only [Real.norm_eq_abs, id] at this
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)] at this
  have hpos : (0 : ℝ) < 16 * C ^ 2 + 1 := by positivity
  have h2 : (16 * C ^ 2 + 1) * Real.log x ^ 4 ≤ x := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos] at this; linarith
  nlinarith [pow_nonneg hl 4]

end OMA.A341322Aux

open OMA.S_oeis_a341322 in
theorem OMA.solution : type_of% @OMA.S_oeis_a341322.main := by
  rintro ⟨C, hC⟩
  obtain ⟨N, hN⟩ := OMA.A341322Aux.eventually_bound C
  have hmono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  apply (Set.finite_Iio (⌈N⌉₊)).subset
  rintro p ⟨k, rfl, hk⟩
  simp only [Set.mem_Iio]
  have h01 : P k < P (k + 1) := hmono (by omega)
  have h12 : P (k + 1) < P (k + 2) := hmono (by omega)
  have hp2 : 2 ≤ P k := (Nat.prime_nth_prime k).two_le
  have key := OMA.A341322Aux.key (P k) (P (k + 1)) (P (k + 2)) (by omega) h01 h12 hk
  set r := P (k + 2) with hr
  set g := r - P k with hg
  have hg1 : 1 ≤ g := by omega
  have hrg : r = P k + g := by omega
  have hr4 : r ≤ 4 * g ^ 2 := by rw [hrg]; nlinarith
  have hlr : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
  have l0 : 0 ≤ Real.log (P k) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P k))
  have l1 : 0 ≤ Real.log (P (k + 1)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P (k + 1)))
  have m0 : Real.log (P k) ≤ Real.log r :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < P k)) (by exact_mod_cast (by omega : P k ≤ r))
  have m1 : Real.log (P (k + 1)) ≤ Real.log r :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < P (k + 1))) (by exact_mod_cast (by omega : P (k + 1) ≤ r))
  have c0 := hC k
  have c1 := hC (k + 1)
  have q0 : C * Real.log (P k) ^ 2 ≤ |C| * Real.log r ^ 2 := by
    have := le_abs_self C
    have := pow_le_pow_left₀ l0 m0 2
    nlinarith [abs_nonneg C, sq_nonneg (Real.log (P k))]
  have q1 : C * Real.log (P (k + 1)) ^ 2 ≤ |C| * Real.log r ^ 2 := by
    have := le_abs_self C
    have := pow_le_pow_left₀ l1 m1 2
    nlinarith [abs_nonneg C, sq_nonneg (Real.log (P (k + 1)))]
  have hgR : (g : ℝ) = ((P (k + 2) : ℝ) - P (k + 1)) + ((P (k + 1) : ℝ) - P k) := by
    rw [hg, Nat.cast_sub (by omega)]; ring
  have hgle : (g : ℝ) ≤ 2 * |C| * Real.log r ^ 2 := by rw [hgR]; linarith
  have hg0 : (0 : ℝ) ≤ g := by positivity
  have hsq : (g : ℝ) ^ 2 ≤ (2 * |C| * Real.log r ^ 2) ^ 2 := pow_le_pow_left₀ hg0 hgle 2
  have hrR : (r : ℝ) ≤ 4 * (g : ℝ) ^ 2 := by exact_mod_cast hr4
  have hfin : (r : ℝ) ≤ 16 * C ^ 2 * Real.log r ^ 4 := by
    have : (2 * |C| * Real.log r ^ 2) ^ 2 = 4 * C ^ 2 * Real.log r ^ 4 := by
      rw [mul_pow, mul_pow, sq_abs]; ring
    nlinarith
  have hrN : (r : ℝ) < N := by
    by_contra hcon
    have := hN r (not_lt.1 hcon)
    linarith
  have : (P k : ℝ) < N := lt_of_le_of_lt (by exact_mod_cast (by omega : P k ≤ r)) hrN
  exact Nat.lt_ceil.2 this
