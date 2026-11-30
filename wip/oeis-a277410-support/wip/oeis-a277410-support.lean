import OMAStatements.S_oeis_a277410
import Mathlib

namespace OMA.A277410Support
open Polynomial OMA.S_oeis_a277410

/-- Weight condition: every nonzero monomial `x^n y^k` of `p` has `k + d ≤ n`. -/
def W (d : ℤ) (p : Polynomial (Polynomial ℚ)) : Prop :=
  ∀ n k : ℕ, ((p.coeff n).coeff k ≠ 0) → (k : ℤ) + d ≤ n

theorem W_zero (d : ℤ) : W d 0 := by
  intro n k h; simp at h

theorem W_mono {d e : ℤ} {p : Polynomial (Polynomial ℚ)} (h : W d p) (hed : e ≤ d) : W e p := by
  intro n k hk; have := h n k hk; omega

theorem W_add {d : ℤ} {p q : Polynomial (Polynomial ℚ)} (hp : W d p) (hq : W d q) :
    W d (p + q) := by
  intro n k h
  simp only [coeff_add] at h
  by_cases h1 : (p.coeff n).coeff k = 0
  · rw [h1, zero_add] at h; exact hq n k h
  · exact hp n k h1

theorem W_sum {ι : Type*} (s : Finset ι) {d : ℤ} (f : ι → Polynomial (Polynomial ℚ))
    (hf : ∀ i ∈ s, W d (f i)) : W d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using W_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact W_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem W_mul {a b : ℤ} {p q : Polynomial (Polynomial ℚ)} (hp : W a p) (hq : W b q) :
    W (a + b) (p * q) := by
  intro n k h
  rw [coeff_mul, finsetSum_coeff] at h
  obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rw [coeff_mul] at hne
  obtain ⟨⟨k1, k2⟩, hk, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hk
  have h1 : (p.coeff i).coeff k1 ≠ 0 := left_ne_zero_of_mul hne2
  have h2 : (q.coeff j).coeff k2 ≠ 0 := right_ne_zero_of_mul hne2
  have e1 := hp i k1 h1
  have e2 := hq j k2 h2
  simp only at hij hk
  omega

theorem W_one : W 0 (1 : Polynomial (Polynomial ℚ)) := by
  intro n k h
  rw [coeff_one] at h
  split_ifs at h with hn
  · subst hn; rw [Polynomial.coeff_one] at h
    split_ifs at h with hk
    · subst hk; simp
    · exact absurd rfl h
  · exact absurd rfl h

theorem W_pow {a : ℤ} {p : Polynomial (Polynomial ℚ)} (hp : W a p) :
    ∀ m : ℕ, W (m * a) (p ^ m) := by
  intro m
  induction m with
  | zero => simpa using W_one
  | succ m ih =>
    rw [pow_succ]
    have := W_mul ih hp
    have e : ((m + 1 : ℕ) : ℤ) * a = (m : ℤ) * a + a := by push_cast; ring
    rw [e]; exact this

theorem W_C {d : ℤ} {c : Polynomial ℚ} (hc : ∀ k : ℕ, c.coeff k ≠ 0 → (k : ℤ) + d ≤ 0) :
    W d (C c) := by
  intro n k h
  rw [coeff_C] at h
  split_ifs at h with hn
  · subst hn; simpa using hc k h
  · exact absurd rfl h

theorem W_X : W 1 (X : Polynomial (Polynomial ℚ)) := by
  intro n k h
  rw [coeff_X] at h
  split_ifs at h with hn
  · subst hn; rw [Polynomial.coeff_one] at h
    split_ifs at h with hk
    · subst hk; simp
    · exact absurd rfl h
  · exact absurd rfl h

theorem W_CX : W (-1) (C (X : Polynomial ℚ)) := by
  apply W_C
  intro k hk
  rw [Polynomial.coeff_X] at hk
  split_ifs at hk with h
  · subst h; norm_num
  · exact absurd rfl hk

theorem W_monomial {d : ℤ} (m : ℕ) (c : Polynomial ℚ)
    (hc : ∀ k : ℕ, c.coeff k ≠ 0 → (k : ℤ) + d ≤ m) : W d (monomial m c) := by
  intro n k h
  rw [coeff_monomial] at h
  split_ifs at h with hn
  · subst hn; exact hc k h
  · exact absurd rfl h

theorem W_integ {d : ℤ} {p : Polynomial (Polynomial ℚ)} (hp : W d p) : W (d + 1) (integ p) := by
  unfold integ
  rw [Polynomial.sum_def]
  apply W_sum
  intro n _
  apply W_monomial
  intro k hk
  rw [Polynomial.coeff_C_mul] at hk
  have := hp n k (right_ne_zero_of_mul hk)
  push_cast; omega

theorem W_comp {a : ℤ} {p q : Polynomial (Polynomial ℚ)} (hp : W a p) (hq : W 1 q) :
    W a (p.comp q) := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
  apply W_sum
  intro n _
  have hC : W (a - n) (C (p.coeff n)) := by
    apply W_C
    intro k hk
    have := hp n k hk
    omega
  have := W_mul hC (W_pow hq n)
  have e : a - n + n * 1 = a := by ring
  rw [e] at this; exact this

/-- Support lemma: `iter i = X + E` with every monomial `x^n y^k` of `E` satisfying `k + 2 ≤ n`. -/
theorem iter_support : ∀ i : ℕ, ∃ E : Polynomial (Polynomial ℚ), iter i = X + E ∧ W 2 E := by
  intro i
  induction i with
  | zero => exact ⟨0, by simp [iter], W_zero 2⟩
  | succ i ih =>
    obtain ⟨E, hE, hW⟩ := ih
    refine ⟨(integ (iter i)).comp
      (Polynomial.C Polynomial.X * iter i + Polynomial.C (1 - Polynomial.X) * Polynomial.X), ?_, ?_⟩
    · rw [iter]
    · have hS : Polynomial.C Polynomial.X * iter i + Polynomial.C (1 - Polynomial.X) * Polynomial.X
          = X + C (X : Polynomial ℚ) * E := by
        rw [hE, map_sub, map_one]; ring
      have hiter1 : W 1 (iter i) := by
        rw [hE]; exact W_add W_X (W_mono hW (by norm_num))
      have hS1 : W 1 (Polynomial.C Polynomial.X * iter i +
          Polynomial.C (1 - Polynomial.X) * Polynomial.X) := by
        rw [hS]
        refine W_add W_X ?_
        have := W_mul W_CX hW
        norm_num at this; exact this
      have hI : W 2 (integ (iter i)) := by
        have := W_integ hiter1; norm_num at this; exact this
      exact W_comp hI hS1

/-- Every monomial `x^n y^k` of `iter i` other than `x` itself has `k + 2 ≤ n`. -/
theorem iter_coeff_eq_zero (i n k : ℕ) (hnk : n < k + 2) (h10 : ¬ (n = 1 ∧ k = 0)) :
    ((iter i).coeff n).coeff k = 0 := by
  obtain ⟨E, hE, hW⟩ := iter_support i
  rw [hE, coeff_add, Polynomial.coeff_add]
  have hX : ((X : Polynomial (Polynomial ℚ)).coeff n).coeff k = 0 := by
    rw [coeff_X]
    split_ifs with hn
    · subst hn; rw [Polynomial.coeff_one]
      split_ifs with hk
      · exact absurd ⟨rfl, hk⟩ h10
      · rfl
    · rfl
  have hEz : (E.coeff n).coeff k = 0 := by
    by_contra hc
    have := hW n k hc
    omega
  rw [hX, hEz, add_zero]

/-- Consequence: `T n k = 0` whenever `n < k + 2`, except `T 1 0 = 1`. -/
theorem T_eq_zero (n k : ℕ) (hnk : n < k + 2) (h10 : ¬ (n = 1 ∧ k = 0)) : T n k = 0 := by
  unfold T
  rw [iter_coeff_eq_zero n n k hnk h10, mul_zero]

/-- For `k ≥ 1`, the column series `Sum_n T(n,k) x^n` is divisible by `x^(k+2)`. -/
theorem column_dvd (k : ℕ) (hk : 1 ≤ k) :
    (PowerSeries.X : PowerSeries ℚ) ^ (k + 2) ∣ PowerSeries.mk (fun n => T n k) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [PowerSeries.coeff_mk]
  exact T_eq_zero m k hm (by omega)

/-- Column `0` is divisible by `x`. -/
theorem column_zero_dvd :
    (PowerSeries.X : PowerSeries ℚ) ∣ PowerSeries.mk (fun n => T n 0) := by
  rw [← pow_one (PowerSeries.X : PowerSeries ℚ), PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [PowerSeries.coeff_mk]
  have : m = 0 := by omega
  subst this
  exact T_eq_zero 0 0 (by norm_num) (by omega)

end OMA.A277410Support
