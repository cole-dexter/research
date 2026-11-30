import OMAStatements.S_oeis_a277410
import Mathlib

namespace OMA.A277410ODE
open Polynomial OMA.S_oeis_a277410
theorem comp_X_add_monomial {R : Type*} [CommRing R] (i : ℕ) (r : R) (q : R[X]) (N : ℕ) (hi : i ≤ N) :
    (monomial i r).comp (X + q) =
      ∑ k ∈ Finset.range (N + 1), hasseDeriv k (monomial i r) * q ^ k := by
  rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, add_comm, add_pow, Finset.mul_sum]
  have hsub : Finset.range (i + 1) ⊆ Finset.range (N + 1) := by
    intro x hx; simp only [Finset.mem_range] at *; omega
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [C_mul_X_pow_eq_monomial, hasseDeriv_monomial, ← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_natCast]
    ring
  · intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    rw [C_mul_X_pow_eq_monomial, hasseDeriv_monomial, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem comp_X_add {R : Type*} [CommRing R] (f q : R[X]) (N : ℕ) (hN : f.natDegree ≤ N) :
    f.comp (X + q) = ∑ k ∈ Finset.range (N + 1), hasseDeriv k f * q ^ k := by
  conv_lhs => rw [f.as_sum_support]
  rw [Polynomial.sum_comp]
  have : ∀ k, hasseDeriv k f = ∑ i ∈ f.support, hasseDeriv k (monomial i (f.coeff i)) := by
    intro k
    conv_lhs => rw [f.as_sum_support]
    rw [map_sum]
  simp_rw [this, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  exact comp_X_add_monomial i (f.coeff i) q N ((le_natDegree_of_mem_supp i hi).trans hN)


theorem integ_eq_sum (p : Polynomial (Polynomial ℚ)) :
    integ p = ∑ n ∈ p.support, monomial (n + 1) (C (((n : ℚ) + 1)⁻¹) * p.coeff n) := by
  unfold integ; rw [Polynomial.sum_def]

theorem coeff_integ_succ (p : Polynomial (Polynomial ℚ)) (n : ℕ) :
    (integ p).coeff (n + 1) = C (((n : ℚ) + 1)⁻¹) * p.coeff n := by
  rw [integ_eq_sum, finsetSum_coeff]
  simp only [coeff_monomial, Nat.add_right_cancel_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, mul_zero]

theorem coeff_integ_zero (p : Polynomial (Polynomial ℚ)) : (integ p).coeff 0 = 0 := by
  rw [integ_eq_sum, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro n _
  rw [coeff_monomial, if_neg (by omega)]

theorem hasseDeriv_integ (m : ℕ) (p : Polynomial (Polynomial ℚ)) :
    hasseDeriv (m + 1) (integ p) = C (C (((m : ℚ) + 1)⁻¹)) * hasseDeriv m p := by
  rw [integ_eq_sum, map_sum]
  conv_rhs => rw [p.as_sum_support, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [hasseDeriv_monomial, hasseDeriv_monomial, C_mul_monomial, Nat.add_sub_add_right]
  congr 1
  have key : ((n + 1).choose (m + 1) : ℚ) * (m + 1) = (n + 1) * (n.choose m : ℚ) := by
    have := Nat.add_one_mul_choose_eq n m
    exact_mod_cast this.symm
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have e : ((n + 1).choose (m + 1) : ℚ) * ((n : ℚ) + 1)⁻¹ = ((m : ℚ) + 1)⁻¹ * (n.choose m : ℚ) := by
    field_simp
    linarith [key]
  have e' : ((((n + 1).choose (m + 1) : ℕ) : Polynomial ℚ)) * C (((n : ℚ) + 1)⁻¹) =
      C (((m : ℚ) + 1)⁻¹) * ((n.choose m : ℕ) : Polynomial ℚ) := by
    rw [← C_eq_natCast, ← C_eq_natCast, ← C_mul, ← C_mul, e]
  rw [← mul_assoc, e', mul_assoc]

/-- Taylor form of one step of the iteration:
`A_{i+1} = x + G_i + Σ_{m ≥ 0} y^(m+1) (∂^m A_i / m!) (A_i - x)^(m+1) / (m+1)`, where
`hasseDeriv m` is `∂^m / m!`; any `N` with `deg_x G_i ≤ N + 1` truncates the sum exactly. -/
theorem iter_succ_taylor (i N : ℕ) (hN : (integ (iter i)).natDegree ≤ N + 1) :
    iter (i + 1) = X + integ (iter i) +
      ∑ m ∈ Finset.range (N + 1), C (C (((m : ℚ) + 1)⁻¹) * Polynomial.X ^ (m + 1)) *
        (hasseDeriv m (iter i) * (iter i - X) ^ (m + 1)) := by
  have harg : Polynomial.C Polynomial.X * iter i + Polynomial.C (1 - Polynomial.X) * Polynomial.X =
      X + C (Polynomial.X : Polynomial ℚ) * (iter i - X) := by
    rw [map_sub, map_one]; ring
  rw [iter, harg, comp_X_add _ _ (N + 1) hN, Finset.sum_range_succ', hasseDeriv_zero,
    LinearMap.id_apply, pow_zero, mul_one]
  have : ∀ m ∈ Finset.range (N + 1),
      hasseDeriv (m + 1) (integ (iter i)) * (C (Polynomial.X : Polynomial ℚ) * (iter i - X)) ^ (m + 1)
        = C (C (((m : ℚ) + 1)⁻¹) * Polynomial.X ^ (m + 1)) *
          (hasseDeriv m (iter i) * (iter i - X) ^ (m + 1)) := by
    intro m _
    rw [hasseDeriv_integ, mul_pow, ← map_pow, map_mul]
    ring
  rw [Finset.sum_congr rfl this]
  ring

theorem coeff_shift (r : ℚ) (j n k : ℕ) (F : Polynomial (Polynomial ℚ)) :
    ((C (C r * Polynomial.X ^ j) * F).coeff n).coeff k =
      if j ≤ k then r * (F.coeff n).coeff (k - j) else 0 := by
  rw [coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  split_ifs <;> simp

/-- Coefficient form of the one-step relation: the coefficient of `x^n y^k` in `A_{i+1}`. -/
theorem iter_succ_coeff (i N n k : ℕ) (hN : (integ (iter i)).natDegree ≤ N + 1) :
    ((iter (i + 1)).coeff n).coeff k =
      (if n = 1 ∧ k = 0 then 1 else 0) + ((integ (iter i)).coeff n).coeff k +
      ∑ m ∈ Finset.range (N + 1),
        if m + 1 ≤ k then ((m : ℚ) + 1)⁻¹ *
          ((hasseDeriv m (iter i) * (iter i - X) ^ (m + 1)).coeff n).coeff (k - (m + 1)) else 0 := by
  rw [iter_succ_taylor i N hN, coeff_add, coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp_rw [coeff_shift]
  congr 2
  rw [coeff_X]
  by_cases hn : n = 1
  · subst hn; simp only [if_true, true_and]; rw [Polynomial.coeff_one]
  · rw [if_neg (Ne.symm hn), if_neg (by tauto)]; simp

end OMA.A277410ODE
