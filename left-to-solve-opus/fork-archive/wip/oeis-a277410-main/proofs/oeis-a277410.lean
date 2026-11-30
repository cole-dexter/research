import OMAStatements.S_oeis_a277410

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
namespace OMA.A277410Iter
open Polynomial OMA.S_oeis_a277410

/-- One step of the iteration: `A ↦ x + (∫ A dx)(y A + (1 - y) x)`. -/
noncomputable def step (A : Polynomial (Polynomial ℚ)) : Polynomial (Polynomial ℚ) :=
  X + (integ A).comp (C X * A + C (1 - X) * X)

theorem iter_succ (i : ℕ) : iter (i + 1) = step (iter i) := rfl

theorem coeff_integ (p : Polynomial (Polynomial ℚ)) (j : ℕ) :
    (integ p).coeff j = if j = 0 then 0 else C (((j - 1 : ℕ) : ℚ) + 1)⁻¹ * p.coeff (j - 1) := by
  unfold integ
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  split_ifs with hj
  · subst hj; simp
  · rw [Finset.sum_eq_single (j - 1)]
    · rw [if_pos (by omega)]
    · intro b _ hb; rw [if_neg (by omega)]
    · intro h; rw [if_pos (by omega)]; simp [Polynomial.notMem_support_iff.mp h]

theorem integ_sub (p q : Polynomial (Polynomial ℚ)) : integ (p - q) = integ p - integ q := by
  ext1 j
  rw [coeff_sub, coeff_integ, coeff_integ, coeff_integ]
  split_ifs <;> simp [mul_sub]

theorem X_pow_dvd_integ {p : Polynomial (Polynomial ℚ)} {m : ℕ} (h : X ^ m ∣ p) :
    X ^ (m + 1) ∣ integ p := by
  rw [X_pow_dvd_iff] at h ⊢
  intro d hd
  rw [coeff_integ]
  split_ifs with h0
  · rfl
  · rw [h (d - 1) (by omega), mul_zero]

theorem X_pow_dvd_comp {p s : Polynomial (Polynomial ℚ)} {k : ℕ} (hp : X ^ k ∣ p) (hs : X ∣ s) :
    X ^ k ∣ p.comp s := by
  obtain ⟨r, rfl⟩ := hp
  rw [mul_comp, X_pow_comp]
  exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hs k) _

theorem sub_dvd_comp_sub (G s t : Polynomial (Polynomial ℚ)) :
    s - t ∣ G.comp s - G.comp t := by
  have h := Polynomial.sub_dvd_eval_sub s t (G.map C)
  rwa [eval_map, eval_map, ← comp, ← comp] at h

theorem comp_sub_comp {G s t : Polynomial (Polynomial ℚ)} {m : ℕ} (hG : X ^ 2 ∣ G)
    (hs : X ∣ s) (ht : X ∣ t) (hst : X ^ m ∣ s - t) :
    X ^ (m + 1) ∣ G.comp s - G.comp t := by
  obtain ⟨H, rfl⟩ := hG
  rw [mul_comp, mul_comp, X_pow_comp, X_pow_comp]
  have e : s ^ 2 * H.comp s - t ^ 2 * H.comp t =
      s ^ 2 * (H.comp s - H.comp t) + (s - t) * ((s + t) * H.comp t) := by ring
  rw [e]
  apply dvd_add
  · have h1 : X ^ m ∣ H.comp s - H.comp t := hst.trans (sub_dvd_comp_sub H s t)
    have h2 : X ^ 2 ∣ s ^ 2 := pow_dvd_pow_of_dvd hs 2
    have h3 : X ^ (2 + m) ∣ s ^ 2 * (H.comp s - H.comp t) := by
      rw [pow_add]; exact mul_dvd_mul h2 h1
    exact (pow_dvd_pow X (by omega)).trans h3
  · rw [pow_succ]
    exact mul_dvd_mul hst (Dvd.dvd.mul_right (dvd_add hs ht) _)

/-- The argument `y A + (1 - y) x` of the substitution. -/
noncomputable def arg (A : Polynomial (Polynomial ℚ)) : Polynomial (Polynomial ℚ) :=
  C X * A + C (1 - X) * X

theorem X_dvd_arg {A : Polynomial (Polynomial ℚ)} (h : X ∣ A) : X ∣ arg A :=
  dvd_add (Dvd.dvd.mul_left h _) (dvd_mul_left _ _)

theorem X_dvd_step {A : Polynomial (Polynomial ℚ)} (h : X ∣ A) : X ∣ step A := by
  unfold step
  refine dvd_add (dvd_refl _) ?_
  have : X ^ 1 ∣ (integ A).comp (C X * A + C (1 - X) * X) :=
    X_pow_dvd_comp ((pow_dvd_pow X (by norm_num : 1 ≤ 0 + 1)).trans
      (X_pow_dvd_integ (pow_zero (X : Polynomial (Polynomial ℚ)) ▸ one_dvd A)))
      (X_dvd_arg h)
  simpa using this

/-- Every iterate has zero constant term in `x`. -/
theorem X_dvd_iter (i : ℕ) : X ∣ iter i := by
  induction i with
  | zero => exact dvd_refl _
  | succ i ih => rw [iter_succ]; exact X_dvd_step ih

/-- One step contracts: agreement modulo `x^m` becomes agreement modulo `x^(m+1)`. -/
theorem step_sub_step {A B : Polynomial (Polynomial ℚ)} {m : ℕ} (hA : X ∣ A) (hB : X ∣ B)
    (hAB : X ^ m ∣ A - B) : X ^ (m + 1) ∣ step A - step B := by
  unfold step
  have e : X + (integ A).comp (C X * A + C (1 - X) * X) - (X + (integ B).comp (C X * B + C (1 - X) * X)) =
      (integ (A - B)).comp (arg A) + ((integ B).comp (arg A) - (integ B).comp (arg B)) := by
    rw [integ_sub, sub_comp]; unfold arg; ring
  rw [e]
  apply dvd_add
  · exact X_pow_dvd_comp (X_pow_dvd_integ hAB) (X_dvd_arg hA)
  · apply comp_sub_comp
    · have := X_pow_dvd_integ (m := 1) (by simpa using hB)
      simpa using this
    · exact X_dvd_arg hA
    · exact X_dvd_arg hB
    · have : arg A - arg B = C X * (A - B) := by unfold arg; ring
      rw [this]; exact Dvd.dvd.mul_left hAB _

theorem iter_succ_sub (i : ℕ) : X ^ (i + 1) ∣ iter (i + 1) - iter i := by
  induction i with
  | zero =>
    rw [zero_add, pow_one]
    exact dvd_sub (X_dvd_iter 1) (X_dvd_iter 0)
  | succ i ih =>
    exact step_sub_step (X_dvd_iter (i + 1)) (X_dvd_iter i) ih

/-- (B) stabilization, divisibility form. -/
theorem iter_sub_iter {n i : ℕ} (h : n ≤ i) : X ^ (n + 1) ∣ iter i - iter n := by
  induction i, h using Nat.le_induction with
  | base => simp
  | succ i hni ih =>
    have e : iter (i + 1) - iter n = (iter (i + 1) - iter i) + (iter i - iter n) := by ring
    rw [e]
    exact dvd_add ((pow_dvd_pow X (by omega)).trans (iter_succ_sub i)) ih

/-- (B) the coefficient of `x^n` is final after `n` steps (indeed coefficients `k ≤ n`). -/
theorem coeff_iter_stable {k n i : ℕ} (hk : k ≤ n) (h : n ≤ i) :
    (iter i).coeff k = (iter n).coeff k := by
  have := (X_pow_dvd_iff.mp (iter_sub_iter h)) k (by omega)
  rw [coeff_sub, sub_eq_zero] at this
  exact this

theorem coeff_iter_eq {n i : ℕ} (h : n ≤ i) : (iter i).coeff n = (iter n).coeff n :=
  coeff_iter_stable le_rfl h

/-- (A) the coefficient-wise limit `A(x,y)` as a power series in `x` over `ℚ[y]`. -/
noncomputable def lim : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => (iter n).coeff n

theorem coeff_lim (n : ℕ) : PowerSeries.coeff n lim = (iter n).coeff n := by
  simp [lim]

theorem coeff_lim_eq {n i : ℕ} (h : n ≤ i) : PowerSeries.coeff n lim = (iter i).coeff n := by
  rw [coeff_lim, coeff_iter_eq h]

/-- The truncation of the limit below `x^(m+1)` agrees with `iter m` modulo `x^(m+1)`. -/
theorem trunc_lim_sub (m : ℕ) : X ^ (m + 1) ∣ PowerSeries.trunc (m + 1) lim - iter m := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, PowerSeries.coeff_trunc, if_pos hd, coeff_lim_eq (by omega : d ≤ m), sub_self]

theorem X_dvd_trunc_lim (m : ℕ) : X ∣ PowerSeries.trunc (m + 1) lim := by
  have h1 : X ∣ PowerSeries.trunc (m + 1) lim - iter m :=
    (dvd_pow_self X (by omega : m + 1 ≠ 0)).trans (trunc_lim_sub m)
  have h2 := dvd_add h1 (X_dvd_iter m)
  rwa [sub_add_cancel] at h2

/-- (C) fixed point, coefficient-wise: the limit satisfies `A = x + G(yA + (1-y)x)` with
`G = ∫ A dx`, where for the coefficient of `x^n` any truncation of `A` of order `≥ n` may be
used in the right-hand side. -/
theorem coeff_lim_fixed {n m : ℕ} (h : n ≤ m) :
    PowerSeries.coeff n lim =
      (X + (integ (PowerSeries.trunc (m + 1) lim)).comp
        (C X * PowerSeries.trunc (m + 1) lim + C (1 - X) * X)).coeff n := by
  have hstep := step_sub_step (m := m + 1) (X_dvd_trunc_lim m) (X_dvd_iter m) (trunc_lim_sub m)
  have hc := (X_pow_dvd_iff.mp hstep) n (by omega)
  rw [coeff_sub, sub_eq_zero, ← iter_succ] at hc
  rw [coeff_lim_eq (by omega : n ≤ m + 1), ← hc]
  rfl

end OMA.A277410Iter

namespace OMA.A277410Main
open Polynomial OMA.S_oeis_a277410 OMA.A277410Support OMA.A277410ODE OMA.A277410Iter

theorem natDegree_integ_le (p : Polynomial (Polynomial ℚ)) :
    (integ p).natDegree ≤ p.natDegree + 1 := by
  rw [integ_eq_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro n hn
  exact (natDegree_monomial_le _).trans (by
    have := le_natDegree_of_mem_supp n hn; omega)

theorem sum_range_ite_le (N k : ℕ) (hk : k ≤ N + 1) (f : ℕ → ℚ) :
    (∑ m ∈ Finset.range (N + 1), if m + 1 ≤ k then f m else 0) = ∑ m ∈ Finset.range k, f m := by
  rw [← Finset.sum_filter]
  congr 1
  ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- Column recurrence at the level of `T` (e.g.f. coefficients):
`T(n+1,k) = T(n,k) + [n = 0 ∧ k = 0] + (n+1)! Σ_{m<k} (1/(m+1)) [x^(n+1) y^(k-m-1)] (∂^m A/m!) (A - x)^(m+1)`,
where `A` may be taken to be any iterate `iter i` with `i ≥ n + k` (here `i = n + k`). -/
theorem T_succ (n k : ℕ) :
    T (n + 1) k = T n k + (if n = 0 ∧ k = 0 then 1 else 0) +
      ((n + 1).factorial : ℚ) * ∑ m ∈ Finset.range k, ((m : ℚ) + 1)⁻¹ *
        ((hasseDeriv m (iter (n + k)) * (iter (n + k) - X) ^ (m + 1)).coeff (n + 1)).coeff
          (k - (m + 1)) := by
  have hN : (integ (iter (n + k))).natDegree ≤ max (iter (n + k)).natDegree k + 1 :=
    (natDegree_integ_le _).trans (by omega)
  have hrec := iter_succ_coeff (n + k) (max (iter (n + k)).natDegree k) (n + 1) k hN
  rw [sum_range_ite_le _ k (by omega)] at hrec
  rw [coeff_integ_succ, Polynomial.coeff_C_mul, coeff_iter_eq (by omega : n ≤ n + k)] at hrec
  have hT : T (n + 1) k = ((n + 1).factorial : ℚ) * ((iter (n + k + 1)).coeff (n + 1)).coeff k := by
    unfold T; rw [coeff_iter_eq (by omega : n + 1 ≤ n + k + 1)]
  rw [hT, hrec]
  unfold T
  rw [Nat.factorial_succ]
  push_cast
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  by_cases h : n = 0 ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp
    ring
  · rw [if_neg (by omega)]
    field_simp
    ring

/-- Base column: `T(n,0) = 1` for `n ≥ 1` and `T(0,0) = 0`. -/
theorem T_col0 (n : ℕ) : T n 0 = if n = 0 then 0 else 1 := by
  induction n with
  | zero => unfold T; simp [iter]
  | succ n ih =>
    rw [T_succ, ih]
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    by_cases h : n = 0 <;> simp [h]

/-- Exponential-polynomial class: `u n = c [n = 0] + Σ_{a=1..m} a^n q_a(n)` with
`deg q_a + 2a ≤ 2m` (this is the class EP(2m) with constant part `c`). -/
def EP (m : ℕ) (c : ℚ) (u : ℕ → ℚ) : Prop :=
  ∃ q : ℕ → Polynomial ℚ, (∀ a ∈ Finset.Icc 1 m, (q a).natDegree + 2 * a ≤ 2 * m) ∧
    ∀ n : ℕ, u n = (if n = 0 then c else 0) +
      ∑ a ∈ Finset.Icc 1 m, (a : ℚ) ^ n * (q a).eval (n : ℚ)

/-- CORE (owned by the architect lane): column `k` lies in EP(2k+2) with constant part `-1`. -/
theorem core (k : ℕ) : EP (k + 1) (-1) (fun n => T n k) := by
  sorry

/-- TRANSFER (owned by the transfer lane): an EP(2m) sequence with nonzero constant part has
o.g.f. times `Π_{j<m} (1 - (j+1)x)^(2(m-1-j)+1)` equal to a polynomial of exact degree `m^2`. -/
theorem transfer (m : ℕ) (c : ℚ) (hc : c ≠ 0) (u : ℕ → ℚ) (hu : EP m c u) :
    ∃ Q : Polynomial ℚ, Q.natDegree = m ^ 2 ∧
      PowerSeries.mk u * ∏ j ∈ Finset.range m, (1 - ((j : ℚ) + 1) • PowerSeries.X) ^ (2 * (m - 1 - j) + 1) =
        (Q : PowerSeries ℚ) := by
  sorry

theorem column_low (k : ℕ) :
    (PowerSeries.X : PowerSeries ℚ) ^ (k + 1) ∣ PowerSeries.mk (fun n => T n k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using column_zero_dvd
  · exact (pow_dvd_pow _ (by omega)).trans (column_dvd k hk)

end OMA.A277410Main

open OMA.S_oeis_a277410 OMA.A277410Main in
theorem OMA.solution : type_of% @OMA.S_oeis_a277410.main := by
  intro k
  obtain ⟨Q, hdeg, hQ⟩ := transfer (k + 1) (-1) (by norm_num) _ (core k)
  have hexp : ∀ j ∈ Finset.range (k + 1), 2 * (k + 1 - 1 - j) + 1 = 2 * (k - j) + 1 := by
    intro j _; omega
  rw [Finset.prod_congr rfl (fun j hj => by rw [hexp j hj])] at hQ
  have hdvd : (PowerSeries.X : PowerSeries ℚ) ^ (k + 1) ∣ (Q : PowerSeries ℚ) := by
    rw [← hQ]; exact dvd_mul_of_dvd_left (column_low k) _
  have hQdvd : (Polynomial.X : Polynomial ℚ) ^ (k + 1) ∣ Q := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have := (PowerSeries.X_pow_dvd_iff.mp hdvd) d hd
    rwa [Polynomial.coeff_coe] at this
  obtain ⟨P, hP⟩ := hQdvd
  have hQ0 : Q ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hdeg
    have : 0 < (k + 1) ^ 2 := by positivity
    omega
  have hP0 : P ≠ 0 := by rintro rfl; rw [mul_zero] at hP; exact hQ0 hP
  refine ⟨P, ?_, ?_⟩
  · have := congrArg Polynomial.natDegree hP
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hP0,
      Polynomial.natDegree_X_pow, hdeg] at this
    nlinarith [this]
  · rw [hQ, hP, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, mul_comm]
