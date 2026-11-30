import OMAStatements.S_oeis_a395605

/-!
Proof for oeis-a395605: the conjecture, as literally written in the entry, fails at `p = 3`.
Write `u k = Lucas(3^k)`. Since `3^k` is odd, `u (k+1) = u k ^ 3 + 3 u k`. By induction
`u k ≡ 1 (mod 3)` and `u (k+1) - u k = (-1)^k 3^(k+1) (3 s + 1)` for some integer `s`.
As `B(3^(k+1)) = u (k+1) - u k`, the quotients `B(3^(k+1)) / 3^(k+1) = (-1)^k (3 s + 1)`
alternate between the residues `1` and `2` modulo `3`. Consecutive terms therefore differ by a
`3`-adic unit, so the sequence has no limit in `ℚ_[3]`.

This is not an exploit of a typo. Numerically the same alternation, between `a(n)` and `-a(n)`
modulo `p`, occurs at every prime `p` inert in `ℚ(√5)` (that is, `p ≡ ±2 mod 5`) that we
tested, while the split primes converge. A sign-twisted variant, with `B(p^k)/p^k` multiplied
by `(p/5)^(k-1)`, appears to converge for every tested prime. That variant is not what the entry
states, and it is not used here.
-/

namespace OMA.A395605Proof

open OMA.S_oeis_a395605

theorem lucas_real (n : ℕ) : (lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [lucas]; norm_num
    | 1, _ => simp [lucas, Real.goldenRatio_add_goldenConj]
    | m + 2, ih =>
      rw [lucas]
      push_cast
      rw [ih (m + 1) (by omega), ih m (by omega)]
      have h1 := Real.goldenRatio_sq
      have h2 := Real.goldenConj_sq
      calc Real.goldenRatio ^ (m + 1) + Real.goldenConj ^ (m + 1) +
            (Real.goldenRatio ^ m + Real.goldenConj ^ m)
          = Real.goldenRatio ^ m * (Real.goldenRatio + 1) +
              Real.goldenConj ^ m * (Real.goldenConj + 1) := by ring
        _ = _ := by rw [← h1, ← h2]; ring

theorem lucas_triple (m : ℕ) (hm : Odd m) :
    (lucas (3 * m) : ℤ) = (lucas m : ℤ) ^ 3 + 3 * (lucas m : ℤ) := by
  have key : (lucas (3 * m) : ℝ) = (lucas m : ℝ) ^ 3 + 3 * (lucas m : ℝ) := by
    rw [lucas_real, lucas_real]
    have hpq : Real.goldenRatio ^ m * Real.goldenConj ^ m = -1 := by
      rw [← mul_pow, Real.goldenRatio_mul_goldenConj, hm.neg_one_pow]
    have e : ∀ x : ℝ, x ^ (3 * m) = (x ^ m) ^ 3 := fun x => by rw [← pow_mul, mul_comm]
    rw [e, e]
    linear_combination (-3 * (Real.goldenRatio ^ m + Real.goldenConj ^ m)) * hpq
  exact_mod_cast key

/-- `u k = Lucas(3^k)` as an integer. -/
def u (k : ℕ) : ℤ := (lucas (3 ^ k) : ℤ)

theorem u_succ (k : ℕ) : u (k + 1) = u k ^ 3 + 3 * u k := by
  unfold u
  rw [pow_succ, mul_comm, lucas_triple _ (Odd.pow (by decide))]

theorem u_mod (k : ℕ) : ∃ t : ℤ, u k = 3 * t + 1 := by
  induction k with
  | zero => exact ⟨0, by simp [u, lucas]⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨9 * t ^ 3 + 9 * t ^ 2 + 3 * t + 3 * t + 1, ?_⟩
    rw [u_succ, ht]; ring

theorem u_diff (k : ℕ) : ∃ s : ℤ, u (k + 1) - u k = (-1) ^ k * 3 ^ (k + 1) * (3 * s + 1) := by
  induction k with
  | zero => exact ⟨0, by simp [u, lucas]⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := u_mod k
    have hd : u (k + 1) = 3 * t + 1 + 3 * ((-1) ^ k * 3 ^ k * (3 * s + 1)) := by
      rw [← ht]; linear_combination hs
    have hf : u (k + 1) = (3 * t + 1) ^ 3 + 3 * (3 * t + 1) := by rw [u_succ, ht]
    refine ⟨3 * s * (-(1 + 3 * t ^ 2 + 2 * t + 3 * t * ((-1) ^ k * 3 ^ k * (3 * s + 1)) +
        ((-1) ^ k * 3 ^ k * (3 * s + 1)) + ((-1) ^ k * 3 ^ k * (3 * s + 1)) ^ 2)) + s +
        (-(1 + 3 * t ^ 2 + 2 * t + 3 * t * ((-1) ^ k * 3 ^ k * (3 * s + 1)) +
        ((-1) ^ k * 3 ^ k * (3 * s + 1)) + ((-1) ^ k * 3 ^ k * (3 * s + 1)) ^ 2)), ?_⟩
    rw [u_succ (k + 1)]
    linear_combination (u (k + 1) ^ 2 + u (k + 1) * (3 * t + 1 + 3 * ((-1) ^ k * 3 ^ k * (3 * s + 1))) +
      (3 * t + 1 + 3 * ((-1) ^ k * 3 ^ k * (3 * s + 1))) ^ 2 + 3) * hd - hf

theorem B_pow (k : ℕ) : B (3 ^ (k + 1)) = u (k + 1) - u k := by
  unfold B
  rw [Nat.sum_divisors_prime_pow Nat.prime_three, Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : ∀ i ∈ Finset.range k, ArithmeticFunction.moebius (3 ^ (i + 1 + 1)) *
      (lucas (3 ^ (k + 1) / 3 ^ (i + 1 + 1)) : ℤ) = 0 := by
    intro i _
    rw [ArithmeticFunction.moebius_apply_prime_pow Nat.prime_three (by omega)]
    simp
  rw [Finset.sum_eq_zero h0, ArithmeticFunction.moebius_apply_prime_pow Nat.prime_three (by omega)]
  rw [pow_zero, Nat.div_one, ArithmeticFunction.moebius_apply_one, zero_add,
    Nat.pow_div (by omega) (by norm_num), show k + 1 - (0 + 1) = k by omega]
  simp [u]
  ring

theorem x_val (j : ℕ) : ∃ s : ℤ,
    ((B (3 ^ (j + 1)) : ℚ_[3]) / (3 : ℚ_[3]) ^ (j + 1)) = (((-1) ^ j * (3 * s + 1) : ℤ) : ℚ_[3]) := by
  obtain ⟨s, hs⟩ := u_diff j
  refine ⟨s, ?_⟩
  rw [B_pow, hs]
  have h3 : (3 : ℚ_[3]) ≠ 0 := by norm_num
  push_cast
  field_simp

theorem no_limit (z : ℚ_[3]) :
    ¬ Filter.Tendsto (fun k : ℕ => (B (3 ^ k) : ℚ_[3]) / (3 : ℚ_[3]) ^ k) Filter.atTop (nhds z) := by
  intro hz
  rw [Metric.tendsto_atTop] at hz
  obtain ⟨N, hN⟩ := hz 1 one_pos
  obtain ⟨s, hs⟩ := x_val N
  obtain ⟨s', hs'⟩ := x_val (N + 1)
  have a1 := hN (N + 1) (by omega)
  have a2 := hN (N + 1 + 1) (by omega)
  rw [dist_eq_norm] at a1 a2
  rw [hs] at a1
  rw [hs'] at a2
  have hlt : ‖((((-1) ^ (N + 1) * (3 * s' + 1) : ℤ) : ℚ_[3]) - (((-1) ^ N * (3 * s + 1) : ℤ) : ℚ_[3]))‖ < 1 := by
    have := Padic.nonarchimedean
      ((((-1) ^ (N + 1) * (3 * s' + 1) : ℤ) : ℚ_[3]) - z) (z - (((-1) ^ N * (3 * s + 1) : ℤ) : ℚ_[3]))
    rw [show ((((-1) ^ (N + 1) * (3 * s' + 1) : ℤ) : ℚ_[3]) - z) +
        (z - (((-1) ^ N * (3 * s + 1) : ℤ) : ℚ_[3])) =
        ((((-1) ^ (N + 1) * (3 * s' + 1) : ℤ) : ℚ_[3]) - (((-1) ^ N * (3 * s + 1) : ℤ) : ℚ_[3]))
        by ring, norm_sub_rev z] at this
    exact lt_of_le_of_lt this (max_lt a2 a1)
  rw [← Int.cast_sub, Padic.norm_intCast_lt_one_iff] at hlt
  have e : (-1) ^ (N + 1) * (3 * s' + 1) - (-1) ^ N * (3 * s + 1) =
      (-1) ^ (N + 1) * (3 * (s' + s) + 2) := by ring
  rw [e] at hlt
  rcases neg_one_pow_eq_or ℤ (N + 1) with h | h <;> rw [h] at hlt <;> omega

end OMA.A395605Proof

open OMA.S_oeis_a395605 OMA.A395605Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a395605.main := by
  intro h
  have h1 : (3 : ℕ) = Nat.nth Nat.Prime (2 - 1) := Nat.nth_prime_one_eq_three.symm
  obtain ⟨z, hz, _⟩ := h 2 3 (by norm_num) h1 (by norm_num) (by norm_num)
  apply no_limit (z : ℚ_[3])
  simpa using hz
