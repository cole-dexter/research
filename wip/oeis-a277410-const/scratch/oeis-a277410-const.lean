import Mathlib

/-!
Constant (z^0) part of the formal columns, for the A277410 skeleton (wip/oeis-a277410-skel).
The definitions F, δ, hdF, Rform below are copied VERBATIM from the skeleton so that this file
compiles standalone; when dropping in, delete them and keep namespace OMA.A277410Aux.Const.
Main results: coeff_zero_Rform (z^0 part of R_k is k + x when every lower column has z^0 part -1),
derivative_coeff_zero_Rform (= third conjunct of L10_R_structure), eq_neg_one_of_derivative and
coeff_zero_of_ode (the z^0 conjunct of Good in L11: alpha.coeff 0 = -1).
-/

namespace OMA.A277410Aux

noncomputable section

abbrev F := Polynomial (Polynomial ℚ)

def δ (p : F) : F :=
  p.sum fun i q => Polynomial.monomial i (Polynomial.derivative q + Polynomial.C (i : ℚ) * q)

def hdF (m : ℕ) (p : F) : F := Polynomial.C (Polynomial.C ((Nat.factorial m : ℚ)⁻¹)) * δ^[m] p

def Rform (β : ℕ → F) (k : ℕ) : F :=
  (∑ m ∈ Finset.Icc 1 k,
      Polynomial.C (Polynomial.C (Polynomial.C ((m : ℚ)⁻¹))) * Polynomial.X ^ m *
        (∑ j ∈ Finset.range k, Polynomial.C (hdF (m - 1) (β j)) * Polynomial.X ^ j) *
        ((∑ j ∈ Finset.range k, Polynomial.C (β j) * Polynomial.X ^ j) -
          Polynomial.C (Polynomial.C Polynomial.X)) ^ m).coeff k

end

namespace Const
open Polynomial

/-- The `z^0` part of `δ p` is the `x`-derivative of the `z^0` part of `p`. -/
theorem coeff_zero_δ (p : F) : (δ p).coeff 0 = derivative (p.coeff 0) := by
  unfold δ
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases h : (0 : ℕ) ∈ p.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; rw [if_neg hb]
    · intro h'; exact absurd h h'
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp h]; simp
    · intro b hb; rw [if_neg]; rintro rfl; exact h hb

theorem coeff_zero_iterate_δ (m : ℕ) (p : F) :
    (δ^[m] p).coeff 0 = derivative^[m] (p.coeff 0) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, coeff_zero_δ]

theorem coeff_zero_hdF (m : ℕ) (p : F) :
    (hdF m p).coeff 0 = C ((Nat.factorial m : ℚ)⁻¹) * derivative^[m] (p.coeff 0) := by
  unfold hdF
  rw [coeff_C_mul, coeff_zero_iterate_δ]

theorem coeff_zero_Rform_eq (β : ℕ → F) (k : ℕ) :
    (Rform β k).coeff 0 =
      (∑ m ∈ Finset.Icc 1 k,
        C (C ((m : ℚ)⁻¹)) * X ^ m *
          (∑ j ∈ Finset.range k, C ((hdF (m - 1) (β j)).coeff 0) * X ^ j) *
          ((∑ j ∈ Finset.range k, C ((β j).coeff 0) * X ^ j) - C X) ^ m).coeff k := by
  unfold Rform
  rw [← Polynomial.constantCoeff_apply, ← Polynomial.coeff_map]
  congr 1
  simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.constantCoeff_apply]


theorem coeff_geom (k a : ℕ) :
    (∑ j ∈ Finset.range k, (X : Polynomial (Polynomial ℚ)) ^ j).coeff a = if a < k then 1 else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem coeff_geom_sq (k : ℕ) :
    ((∑ j ∈ Finset.range (k + 1), (X : Polynomial (Polynomial ℚ)) ^ j) ^ 2).coeff k = (k + 1 : ℕ) := by
  rw [pow_two, coeff_mul]
  rw [Finset.sum_congr rfl (fun x hx => by
    rw [coeff_geom, coeff_geom, if_pos (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega),
      if_pos (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega), mul_one])]
  rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, mul_one]

/-- The `z^0` part of the right-hand side, once all lower columns have `z^0` part `-1`:
it is `k + x` for `k ≥ 1` and `0` for `k = 0`. -/
theorem coeff_zero_Rform (β : ℕ → F) (k : ℕ) (hβ : ∀ j < k, (β j).coeff 0 = -1) :
    (Rform β k).coeff 0 = if k = 0 then 0 else C (k : ℚ) + X := by
  rw [coeff_zero_Rform_eq]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [if_neg (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hb : ∀ j ∈ Finset.range (k + 1), C ((β j).coeff 0) * (X : Polynomial (Polynomial ℚ)) ^ j =
      -(X ^ j) := by
    intro j hj; rw [hβ j (Finset.mem_range.mp hj)]; rw [map_neg, map_one]; ring
  have hd : ∀ m ∈ Finset.Icc 1 (k + 1), ∀ j ∈ Finset.range (k + 1),
      C ((hdF (m - 1) (β j)).coeff 0) * (X : Polynomial (Polynomial ℚ)) ^ j =
        if m = 1 then -(X ^ j) else 0 := by
    intro m hm j hj
    rw [coeff_zero_hdF, hβ j (Finset.mem_range.mp hj)]
    split_ifs with h1
    · subst h1; simp only [Nat.sub_self, Function.iterate_zero, id, Nat.factorial_zero,
        Nat.cast_one, inv_one, map_one, one_mul, map_neg]; ring
    · obtain ⟨r, hr⟩ : ∃ r, m - 1 = r + 1 := ⟨m - 2, by have := Finset.mem_Icc.mp hm; omega⟩
      rw [hr, Function.iterate_succ_apply, derivative_neg, derivative_one, neg_zero,
        iterate_derivative_zero]
      simp
  rw [Finset.sum_eq_single 1]
  · rw [Finset.sum_congr rfl (hd 1 (by simp)), Finset.sum_congr rfl hb]
    simp only [if_true, Finset.sum_neg_distrib, pow_one]
    set G := ∑ j ∈ Finset.range (k + 1), (X : Polynomial (Polynomial ℚ)) ^ j with hG
    have e : C (C ((1 : ℕ) : ℚ)⁻¹) * X * -G * (-G - C X) = X * (G ^ 2 + C X * G) := by
      simp; ring
    rw [e, coeff_X_mul, coeff_add, coeff_C_mul, coeff_geom_sq, hG, coeff_geom, if_pos (by omega)]
    rw [show (C ((((k + 1 : ℕ)) : ℚ)) : Polynomial ℚ) = ((k + 1 : ℕ) : Polynomial ℚ) by simp]
    push_cast; ring
  · intro m hm hm1
    rw [Finset.sum_congr rfl (hd m hm)]
    simp [hm1]
  · intro h; simp at h

/-- The `x`-derivative of the `z^0` part of the right-hand side is `[k ≥ 1]` (third part of L10). -/
theorem derivative_coeff_zero_Rform (β : ℕ → F) (k : ℕ) (hβ : ∀ j < k, (β j).coeff 0 = -1) :
    derivative ((Rform β k).coeff 0) = C (if k = 0 then (0 : ℚ) else 1) := by
  rw [coeff_zero_Rform β k hβ]
  split_ifs <;> simp

/-- A polynomial `p` with `p' = p + 1` is `-1` (unique polynomial solution). -/
theorem eq_neg_one_of_derivative {p : Polynomial ℚ} (h : derivative p = p + 1) : p = -1 := by
  have hq : derivative (p + 1) = p + 1 := by rw [derivative_add, derivative_one, add_zero, h]
  set q := p + 1 with hqdef
  have hq0 : q = 0 := by
    by_contra hne
    by_cases hd : q.natDegree = 0
    · have hc : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hd
      rw [hc, derivative_C] at hq
      exact hne (hc.trans hq.symm)
    · have h1 := natDegree_derivative_lt (p := q) hd
      rw [hq] at h1
      exact lt_irrefl _ h1
  linear_combination hq0

/-- The constant part of the solver (part of L11): if `δ α = c + α + δ ρ` and the `z^0` part of `ρ`
has derivative `1 - c`, then the `z^0` part of `α` is exactly `-1`. -/
theorem coeff_zero_of_ode (c : ℚ) (α ρ : F) (hpoly : derivative (ρ.coeff 0) = C (1 - c))
    (hα : δ α = C (C c) + α + δ ρ) : α.coeff 0 = -1 := by
  have h := congrArg (fun p : F => p.coeff 0) hα
  simp only [coeff_add, coeff_zero_δ, coeff_C_zero, hpoly] at h
  apply eq_neg_one_of_derivative
  rw [h]; simp; ring

end Const
end OMA.A277410Aux
