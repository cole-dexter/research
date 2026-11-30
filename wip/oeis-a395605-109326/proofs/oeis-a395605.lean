import OMAStatements.S_oeis_a395605

/-!
Disproof of the statement of oeis-a395605 in open PR 109326, which asserts that for every prime
`p ≠ 2, 5` the sequence `u p k` is `p`-adically Cauchy and eventually congruent to `u p 0` mod `p`.
At `p = 3` this fails: with `v k = Lucas(3^k)` one has `v (k+1) = v k ^ 3 + 3 v k`, hence
`u 3 k = (-1)^k (3 s + 1)` for some integer `s`, so `u 3 k mod 3` alternates between `1` and `2`.
-/

namespace OMA.A395605Disproof

/-- The Lucas numbers by their recursion. -/
def luc : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => luc (n + 1) + luc n

theorem fibMatrix_sq : OMA.S_oeis_a395605.fibMatrix ^ 2 = OMA.S_oeis_a395605.fibMatrix + 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_oeis_a395605.fibMatrix, sq, Matrix.mul_apply, Fin.sum_univ_two]

theorem lucas_eq (n : ℕ) : OMA.S_oeis_a395605.lucas n = (luc n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [OMA.S_oeis_a395605.lucas, luc, Matrix.trace_one]
    | 1, _ => simp [OMA.S_oeis_a395605.lucas, luc, OMA.S_oeis_a395605.fibMatrix, Matrix.trace, Fin.sum_univ_two]
    | m + 2, ih =>
      have h : OMA.S_oeis_a395605.fibMatrix ^ (m + 2) =
          OMA.S_oeis_a395605.fibMatrix ^ (m + 1) + OMA.S_oeis_a395605.fibMatrix ^ m := by
        rw [pow_add, fibMatrix_sq, mul_add, mul_one, pow_succ]
      have e : OMA.S_oeis_a395605.lucas (m + 2) =
          OMA.S_oeis_a395605.lucas (m + 1) + OMA.S_oeis_a395605.lucas m := by
        simp only [OMA.S_oeis_a395605.lucas]; rw [h, Matrix.trace_add]
      rw [e, ih (m + 1) (by omega), ih m (by omega), luc]; push_cast; ring


theorem lucas_real (n : ℕ) : (luc n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [luc]; norm_num
    | 1, _ => simp [luc, Real.goldenRatio_add_goldenConj]
    | m + 2, ih =>
      rw [luc]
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
    (luc (3 * m) : ℤ) = (luc m : ℤ) ^ 3 + 3 * (luc m : ℤ) := by
  have key : (luc (3 * m) : ℝ) = (luc m : ℝ) ^ 3 + 3 * (luc m : ℝ) := by
    rw [lucas_real, lucas_real]
    have hpq : Real.goldenRatio ^ m * Real.goldenConj ^ m = -1 := by
      rw [← mul_pow, Real.goldenRatio_mul_goldenConj, hm.neg_one_pow]
    have e : ∀ x : ℝ, x ^ (3 * m) = (x ^ m) ^ 3 := fun x => by rw [← pow_mul, mul_comm]
    rw [e, e]
    linear_combination (-3 * (Real.goldenRatio ^ m + Real.goldenConj ^ m)) * hpq
  exact_mod_cast key

/-- `u k = Lucas(3^k)` as an integer. -/
def u (k : ℕ) : ℤ := (luc (3 ^ k) : ℤ)

theorem u_succ (k : ℕ) : u (k + 1) = u k ^ 3 + 3 * u k := by
  unfold u
  rw [pow_succ, mul_comm, lucas_triple _ (Odd.pow (by decide))]

theorem u_mod (k : ℕ) : ∃ t : ℤ, u k = 3 * t + 1 := by
  induction k with
  | zero => exact ⟨0, by simp [u, luc]⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨9 * t ^ 3 + 9 * t ^ 2 + 3 * t + 3 * t + 1, ?_⟩
    rw [u_succ, ht]; ring

theorem u_diff (k : ℕ) : ∃ s : ℤ, u (k + 1) - u k = (-1) ^ k * 3 ^ (k + 1) * (3 * s + 1) := by
  induction k with
  | zero => exact ⟨0, by simp [u, luc]⟩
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

theorem u_mod3 (k : ℕ) : OMA.S_oeis_a395605.u 3 k % 3 = if k % 2 = 0 then 1 else 2 := by
  obtain ⟨s, hs⟩ := u_diff k
  have hq : OMA.S_oeis_a395605.u 3 k = (-1) ^ k * (3 * s + 1) := by
    unfold OMA.S_oeis_a395605.u
    rw [lucas_eq, lucas_eq]
    have : ((luc (3 ^ (k + 1)) : ℤ) - (luc (3 ^ k) : ℤ)) = u (k + 1) - u k := rfl
    push_cast
    rw [this, hs, show ((-1 : ℤ) ^ k * 3 ^ (k + 1) * (3 * s + 1)) = ((-1) ^ k * (3 * s + 1)) * 3 ^ (k + 1) by ring,
      Int.mul_ediv_cancel _ (by positivity)]
  rw [hq]
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hj, ← two_mul, pow_mul]; norm_num
  · rw [hj, pow_succ, pow_mul]; norm_num

end OMA.A395605Disproof

open OMA.A395605Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a395605.main) := by
  intro h
  obtain ⟨h1, -⟩ := h 3 Nat.prime_three (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := h1 1
  have e := hN N le_rfl (N + 1) (by omega)
  simp only [pow_one, Nat.cast_ofNat] at e
  rw [u_mod3, u_mod3] at e
  split_ifs at e <;> omega
