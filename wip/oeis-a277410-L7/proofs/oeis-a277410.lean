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

/-!
Skeleton for OEIS A277410 (Hanna's column conjecture). Plan:
* `col k` is the e.g.f. of column `k` (coefficient extraction from `iter n`, stabilized).
* Column ODE (L3): `col k ' = [k = 0] + col k + (Rfam col k) '`, `col k (0) = 0`, derived from the
  iteration by a polynomial Taylor identity (no general bivariate substitution).
* Formal exponential polynomials live in `F := ℚ[x][z]` (outer `z` stands for `e^x`), evaluated
  by the ring hom `ev`. A formal family `α k` solving the same ODE exists with weight bounds
  (L5, from L10 and L11), and `col k = ev (α k)` by uniqueness (L7).
* Borel/Laplace transfer turns the exponential-polynomial shape into the rational o.g.f. (T-lemmas).
-/

namespace OMA.A277410Aux

open OMA.S_oeis_a277410

noncomputable section

/-! ## Basic objects -/

/-- Stabilized coefficient of `x^n y^k` of the fixed point. -/
def a (n k : ℕ) : ℚ := ((iter n).coeff n).coeff k

/-- The e.g.f. of column `k` (coefficients `a n k`). -/
def col (k : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => a n k

/-- Formal integral of a power series. -/
def integPS (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else PowerSeries.coeff (n - 1) f / n

/-- Hasse derivative of a power series: `f^(m) / m!`. -/
def hdPS (m : ℕ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  ((Nat.factorial m : ℚ)⁻¹) • (⇑(PowerSeries.derivative ℚ))^[m] f

/-- The column right-hand side: `R_k = [y^k] Σ_{m=1..k} y^m (1/m) hd_{m-1}(A) (A - x)^m`,
where `A = Σ_{j<k} c_j y^j` (columns `≥ k` cannot contribute to `y^k`). -/
def Rfam (c : ℕ → PowerSeries ℚ) (k : ℕ) : PowerSeries ℚ :=
  (∑ m ∈ Finset.Icc 1 k,
      Polynomial.C (((m : ℚ)⁻¹) • (1 : PowerSeries ℚ)) * Polynomial.X ^ m *
        (∑ j ∈ Finset.range k, Polynomial.C (hdPS (m - 1) (c j)) * Polynomial.X ^ j) *
        ((∑ j ∈ Finset.range k, Polynomial.C (c j) * Polynomial.X ^ j) -
          Polynomial.C PowerSeries.X) ^ m).coeff k

/-- Formal exponential polynomials: outer variable `z = e^x`, inner variable `x`. -/
abbrev F := Polynomial (Polynomial ℚ)

/-- Evaluation `z ↦ e^x`, `x ↦ X`. -/
def ev : F →+* PowerSeries ℚ :=
  Polynomial.eval₂RingHom Polynomial.coeToPowerSeries.ringHom (PowerSeries.exp ℚ)

/-- Formal `d/dx`: `d (x^m z^a) = m x^(m-1) z^a + a x^m z^a`. -/
def δ (p : F) : F :=
  p.sum fun i q => Polynomial.monomial i (Polynomial.derivative q + Polynomial.C (i : ℚ) * q)

/-- Formal Hasse derivative. -/
def hdF (m : ℕ) (p : F) : F := Polynomial.C (Polynomial.C ((Nat.factorial m : ℚ)⁻¹)) * δ^[m] p

/-- Formal version of `Rfam`. -/
def Rform (β : ℕ → F) (k : ℕ) : F :=
  (∑ m ∈ Finset.Icc 1 k,
      Polynomial.C (Polynomial.C (Polynomial.C ((m : ℚ)⁻¹))) * Polynomial.X ^ m *
        (∑ j ∈ Finset.range k, Polynomial.C (hdF (m - 1) (β j)) * Polynomial.X ^ j) *
        ((∑ j ∈ Finset.range k, Polynomial.C (β j) * Polynomial.X ^ j) -
          Polynomial.C (Polynomial.C Polynomial.X)) ^ m).coeff k

/-- Weight filtration: every `x^m z^i` term has `m + 2 i ≤ w`. -/
def Wt (w : ℕ) (p : F) : Prop :=
  ∀ i, p.coeff i = 0 ∨ (p.coeff i).natDegree + 2 * i ≤ w

/-- Shape of column `k`: constant part `-1`, and `deg p_i + 2 i ≤ 2k+2` for `i ≥ 1`. -/
def Good (k : ℕ) (α : F) : Prop :=
  α.coeff 0 = -1 ∧ ∀ i, 1 ≤ i → α.coeff i = 0 ∨ (α.coeff i).natDegree + 2 * i ≤ 2 * k + 2

/-- `n! [x^n] f` as an ordinary generating function. -/
def Borel (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (Nat.factorial n : ℚ) * PowerSeries.coeff n f

/-- The denominator of the conjecture. -/
def Dk (k : ℕ) : PowerSeries ℚ :=
  ∏ j ∈ Finset.range (k + 1), (1 - ((j : ℚ) + 1) • PowerSeries.X) ^ (2 * (k - j) + 1)

/-! ## Group A: the iteration (bivariate, hardest) -/

/-- L1 (support). `iter` has no monomial `x^n y^k` with `n ≤ k` at stage `n` (indeed `A - x` only
has monomials with `k ≤ n - 2`). -/
theorem L1_support (n k : ℕ) (h : n ≤ k) : a n k = 0 := by
  show ((iter n).coeff n).coeff k = 0
  exact OMA.A277410Support.iter_coeff_eq_zero n n k (by omega) (by omega)

/-- L2 (stabilization): coefficient `n` of `iter i` is final once `i ≥ n`. -/
theorem L2_stable (i n : ℕ) (h : n ≤ i) : (iter i).coeff n = (iter n).coeff n := by
  exact OMA.A277410Iter.coeff_iter_eq h

/-- L3a (polynomial Taylor formula with a polynomial increment). -/
theorem L3a_taylor (p h : Polynomial (Polynomial ℚ)) (N : ℕ) (hN : p.natDegree ≤ N) :
    p.comp (Polynomial.X + h) =
      ∑ m ∈ Finset.range (N + 1), Polynomial.hasseDeriv m p * h ^ m := by
  exact OMA.A277410ODE.comp_X_add p h N hN

/-- L3b (iteration in Taylor form). -/
theorem L3b_iter_taylor (i N : ℕ) (hN : (integ (iter i)).natDegree ≤ N) :
    iter (i + 1) = Polynomial.X + integ (iter i) +
      ∑ m ∈ Finset.Icc 1 N, Polynomial.hasseDeriv m (integ (iter i)) *
        (Polynomial.C Polynomial.X * (iter i - Polynomial.X)) ^ m := by
  have harg : Polynomial.C Polynomial.X * iter i + Polynomial.C (1 - Polynomial.X) * Polynomial.X =
      Polynomial.X + Polynomial.C Polynomial.X * (iter i - Polynomial.X) := by
    rw [map_sub, map_one]; ring
  have hIcc : ∀ (M : ℕ) (f : ℕ → Polynomial (Polynomial ℚ)),
      ∑ m ∈ Finset.Icc 1 M, f m = ∑ m ∈ Finset.range M, f (m + 1) := by
    intro M f
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
  rw [show iter (i + 1) = Polynomial.X + (integ (iter i)).comp
      (Polynomial.C Polynomial.X * iter i + Polynomial.C (1 - Polynomial.X) * Polynomial.X) from rfl,
    harg, L3a_taylor _ _ N hN, Finset.sum_range_succ', Polynomial.hasseDeriv_zero,
    LinearMap.id_apply, pow_zero, mul_one, hIcc]
  ring

/-! ### Helpers for L3c (swap of variables, agreement modulo `x^(n+1)` and `y^k`) -/

def Φ : Polynomial (Polynomial ℚ) →+* Polynomial (PowerSeries ℚ) :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom (algebraMap ℚ (PowerSeries ℚ)))
    (Polynomial.C PowerSeries.X)

theorem Φ_coeff (p : Polynomial (Polynomial ℚ)) (n k : ℕ) :
    PowerSeries.coeff n ((Φ p).coeff k) = (p.coeff n).coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, map_add, hp, hq, Polynomial.coeff_add,
      Polynomial.coeff_add]
  | monomial i c =>
    simp only [Φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Polynomial.coe_mapRingHom,
      ← map_pow, Polynomial.coeff_mul_C, Polynomial.coeff_map, Polynomial.coeff_monomial]
    change PowerSeries.coeff n (PowerSeries.C (c.coeff k) * PowerSeries.X ^ i) = _
    rw [PowerSeries.coeff_C_mul_X_pow]
    split_ifs <;> simp_all

/-- Agreement of the `x^i` coefficients (`i ≤ n`) of the `y^j` coefficients (`j < k`). -/
def E (n k : ℕ) (P Q : Polynomial (PowerSeries ℚ)) : Prop :=
  ∀ j < k, ∀ i ≤ n, PowerSeries.coeff i (P.coeff j) = PowerSeries.coeff i (Q.coeff j)

theorem E_refl (n k : ℕ) (P : Polynomial (PowerSeries ℚ)) : E n k P P := fun _ _ _ _ => rfl

theorem E_sub {n k : ℕ} {P P' Q Q' : Polynomial (PowerSeries ℚ)} (h1 : E n k P P') (h2 : E n k Q Q') :
    E n k (P - Q) (P' - Q') := by
  intro j hj i hi
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, map_sub, map_sub, h1 j hj i hi, h2 j hj i hi]

theorem E_mul {n k : ℕ} {P P' Q Q' : Polynomial (PowerSeries ℚ)} (h1 : E n k P P') (h2 : E n k Q Q') :
    E n k (P * Q) (P' * Q') := by
  intro j hj i hi
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro ab hab
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro uv huv
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
  rw [h1 ab.1 (by omega) uv.1 (by omega), h2 ab.2 (by omega) uv.2 (by omega)]

theorem E_pow {n k : ℕ} {P P' : Polynomial (PowerSeries ℚ)} (h : E n k P P') (m : ℕ) :
    E n k (P ^ m) (P' ^ m) := by
  induction m with
  | zero => exact E_refl n k 1
  | succ m ih => rw [pow_succ, pow_succ]; exact E_mul ih h


theorem colPoly_coeff (c : ℕ → PowerSeries ℚ) (k j : ℕ) :
    (∑ j' ∈ Finset.range k, Polynomial.C (c j') * Polynomial.X ^ j').coeff j =
      if j < k then c j else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem E_D (n k : ℕ) :
    E n k (Φ (iter (n + k) - Polynomial.X))
      ((∑ j ∈ Finset.range k, Polynomial.C (col j) * Polynomial.X ^ j) -
        Polynomial.C PowerSeries.X) := by
  intro j hj i hi
  rw [Φ_coeff, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_sub, colPoly_coeff,
    if_pos hj, map_sub, L2_stable (n + k) i (by omega), col, PowerSeries.coeff_mk, a,
    Polynomial.coeff_C, Polynomial.coeff_X]
  congr 1
  by_cases h1 : i = 1
  · subst h1
    by_cases h0 : j = 0
    · subst h0; simp
    · simp [h0, Polynomial.coeff_one]
  · rw [if_neg (Ne.symm h1)]
    by_cases h0 : j = 0
    · subst h0; simp [PowerSeries.coeff_X, h1]
    · simp [h0]

theorem E_H (n k r : ℕ) (hr : r < k) :
    E n k (Φ (Polynomial.hasseDeriv r (iter (n + k))))
      (∑ j ∈ Finset.range k, Polynomial.C (hdPS r (col j)) * Polynomial.X ^ j) := by
  intro j hj i hi
  rw [Φ_coeff, Polynomial.hasseDeriv_coeff, colPoly_coeff, if_pos hj,
    L2_stable (n + k) (i + r) (by omega), ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
    hdPS, PowerSeries.coeff_smul, PowerSeries.coeff_iterate_derivative, col, PowerSeries.coeff_mk, a,
    Nat.ascFactorial_eq_factorial_mul_choose]
  have hf : ((Nat.factorial r : ℕ) : ℚ) ≠ 0 := by positivity
  rw [smul_eq_mul]
  push_cast
  field_simp

/-- L3c (column equation, undifferentiated). -/
theorem L3c_column (k : ℕ) :
    col k = (if k = 0 then PowerSeries.X else 0) + integPS (col k) + Rfam col k := by
  ext n
  have hL : PowerSeries.coeff n (col k) = ((iter (n + k + 1)).coeff n).coeff k := by
    rw [col, PowerSeries.coeff_mk, a, L2_stable (n + k + 1) n (by omega)]
  have h1 : ((Polynomial.X : Polynomial (Polynomial ℚ)).coeff n).coeff k =
      PowerSeries.coeff n (if k = 0 then PowerSeries.X else 0) := by
    rw [Polynomial.coeff_X]
    by_cases hn : n = 1
    · subst hn
      by_cases hk : k = 0
      · subst hk; simp
      · simp [hk, Polynomial.coeff_one]
    · rw [if_neg (Ne.symm hn)]
      by_cases hk : k = 0
      · subst hk; simp [PowerSeries.coeff_X, hn]
      · simp [hk]
  have h2 : ((integ (iter (n + k))).coeff n).coeff k = PowerSeries.coeff n (integPS (col k)) := by
    rw [integPS, PowerSeries.coeff_mk]
    rcases n with _ | n
    · rw [OMA.A277410ODE.coeff_integ_zero]; simp
    · rw [OMA.A277410ODE.coeff_integ_succ, Polynomial.coeff_C_mul, if_neg (by omega),
        Nat.add_sub_cancel, col, PowerSeries.coeff_mk, a, L2_stable (n + 1 + k) n (by omega)]
      push_cast
      ring
  have e : ∀ m, 1 ≤ m →
      Polynomial.hasseDeriv m (integ (iter (n + k))) *
          (Polynomial.C Polynomial.X * (iter (n + k) - Polynomial.X)) ^ m =
        Polynomial.C (Polynomial.C ((m : ℚ)⁻¹) * Polynomial.X ^ m) *
          (Polynomial.hasseDeriv (m - 1) (iter (n + k)) * (iter (n + k) - Polynomial.X) ^ m) := by
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [OMA.A277410ODE.hasseDeriv_integ, mul_pow, ← map_pow, map_mul, Nat.add_sub_cancel]
    push_cast
    ring
  have h3 : ∑ m ∈ Finset.Icc 1 (max (integ (iter (n + k))).natDegree k),
      ((Polynomial.hasseDeriv m (integ (iter (n + k))) *
          (Polynomial.C Polynomial.X * (iter (n + k) - Polynomial.X)) ^ m).coeff n).coeff k =
      PowerSeries.coeff n (Rfam col k) := by
    rw [Rfam, Polynomial.finsetSum_coeff, map_sum]
    have hsub : Finset.Icc 1 k ⊆ Finset.Icc 1 (max (integ (iter (n + k))).natDegree k) := by
      intro m hm; simp only [Finset.mem_Icc] at *; omega
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro m hm
      obtain ⟨hm1, hmk⟩ := Finset.mem_Icc.mp hm
      rw [e m hm1, OMA.A277410ODE.coeff_shift, if_pos hmk]
      have hre : ∀ (r : PowerSeries ℚ) (H D : Polynomial (PowerSeries ℚ)),
          Polynomial.C r * Polynomial.X ^ m * H * D ^ m =
            Polynomial.C r * (Polynomial.X ^ m * (H * D ^ m)) := by
        intro r H D; ring
      rw [hre, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_pos hmk, smul_one_mul,
        PowerSeries.coeff_smul, smul_eq_mul]
      congr 1
      rw [← Φ_coeff, map_mul, map_pow]
      exact (E_mul (E_H n k (m - 1) (by omega)) (E_pow (E_D n k) m)) (k - m) (by omega) n le_rfl
    · intro m hm hnot
      simp only [Finset.mem_Icc, not_and, not_le] at hm hnot
      rw [e m hm.1, OMA.A277410ODE.coeff_shift, if_neg (by omega)]
  rw [hL, L3b_iter_taylor (n + k) (max (integ (iter (n + k))).natDegree k) (le_max_left _ _)]
  simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff, map_add]
  rw [h1, h2, h3]

/-- L3d: the formal integral is a right inverse of the derivative. -/
theorem L3d_deriv_integ (f : PowerSeries ℚ) : PowerSeries.derivative ℚ (integPS f) = f := by
  ext n
  rw [PowerSeries.coeff_derivative, integPS, PowerSeries.coeff_mk, if_neg (by omega)]
  simp only [Nat.add_sub_cancel]
  have : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- L3 (column ODE). -/
theorem L3_ode (k : ℕ) :
    PowerSeries.derivative ℚ (col k) =
        PowerSeries.C (if k = 0 then (1 : ℚ) else 0) + col k +
          PowerSeries.derivative ℚ (Rfam col k) ∧
      PowerSeries.constantCoeff (col k) = 0 := by
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [L3c_column k]
    rw [map_add, map_add, L3d_deriv_integ]
    congr 2
    split_ifs <;> simp
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, col, PowerSeries.coeff_mk]
    exact L1_support 0 k (by omega)

/-- L4 (uniqueness for the ODE `f' = c + f + h'`, `f(0) = 0`). -/
theorem L4_unique (c : ℚ) (f g h : PowerSeries ℚ)
    (hf : PowerSeries.derivative ℚ f = PowerSeries.C c + f + PowerSeries.derivative ℚ h)
    (hg : PowerSeries.derivative ℚ g = PowerSeries.C c + g + PowerSeries.derivative ℚ h)
    (hf0 : PowerSeries.constantCoeff f = 0) (hg0 : PowerSeries.constantCoeff g = 0) : f = g := by
  have hd : PowerSeries.derivative ℚ (f - g) = f - g := by
    rw [map_sub, hf, hg]; ring
  have h0 : PowerSeries.constantCoeff (f - g) = 0 := by
    rw [map_sub, hf0, hg0, sub_zero]
  have hz : ∀ n, PowerSeries.coeff n (f - g) = 0 := by
    intro n
    induction n with
    | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
    | succ n ih =>
      have := congrArg (PowerSeries.coeff n) hd
      rw [PowerSeries.coeff_derivative, ih] at this
      have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
      exact (mul_eq_zero.mp this).resolve_right hn
  have : f - g = 0 := by ext n; rw [hz n, map_zero]
  exact sub_eq_zero.mp this

/-! ## Group B: evaluation of formal exponential polynomials -/

/-- L8a: `ev` intertwines `δ` and `d/dx`. -/
theorem L8a_ev_δ (p : F) : ev (δ p) = PowerSeries.derivative ℚ (ev p) := by
  sorry

/-- L8: `ev` intertwines the Hasse derivatives. -/
theorem L8_ev_hd (m : ℕ) (p : F) : ev (hdF m p) = hdPS m (ev p) := by
  sorry

/-- L9: `ev` maps `Rform` to `Rfam`. -/
theorem L9_ev_R (β : ℕ → F) (k : ℕ) : ev (Rform β k) = Rfam (fun j => ev (β j)) k := by
  sorry

/-- L4b: constant coefficient of `ev`. -/
theorem L4b_ev_const (p : F) :
    PowerSeries.constantCoeff (ev p) = ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).eval 0 := by
  sorry

/-! ## Group C: weights (formal algebra) -/

/-- L10a: weights add under products. -/
theorem L10a_wt_mul (v w : ℕ) (p q : F) (hp : Wt v p) (hq : Wt w q) : Wt (v + w) (p * q) := by
  sorry

/-- L10b: `δ` does not raise weight. -/
theorem L10b_wt_δ (w : ℕ) (p : F) (hp : Wt w p) : Wt w (δ p) := by
  sorry

/-- L10c: weights are monotone and closed under sums and scalars. -/
theorem L10c_wt_add (w : ℕ) (p q : F) (hp : Wt w p) (hq : Wt w q) : Wt w (p + q) := by
  sorry

/-- L10 (structure of the right-hand side): weight `≤ 2k+2`, resonant `z^1` part of weight
`≤ 2k+1`, and polynomial part with derivative `[k ≥ 1]`. -/
theorem L10_R_structure (β : ℕ → F) (k : ℕ) (hβ : ∀ j < k, Good j (β j)) :
    Wt (2 * k + 2) (Rform β k) ∧
      ((Rform β k).coeff 1 = 0 ∨ ((Rform β k).coeff 1).natDegree + 2 ≤ 2 * k + 1) ∧
      Polynomial.derivative ((Rform β k).coeff 0) = Polynomial.C (if k = 0 then (0 : ℚ) else 1) := by
  sorry

/-- L11 (formal solver of `α' = c + α + ρ'`, `α(0) = 0`, with resonance). -/
theorem L11_solve (k : ℕ) (c : ℚ) (ρ : F) (hw : Wt (2 * k + 2) ρ)
    (hres : ρ.coeff 1 = 0 ∨ (ρ.coeff 1).natDegree + 2 ≤ 2 * k + 1)
    (hpoly : Polynomial.derivative (ρ.coeff 0) = Polynomial.C (1 - c)) :
    ∃ α : F, Good k α ∧ δ α = Polynomial.C (Polynomial.C c) + α + δ ρ ∧
      PowerSeries.constantCoeff (ev α) = 0 := by
  sorry

/-- L5 (recursive construction of the formal columns, from L10 and L11). -/
theorem L5_formal :
    ∃ α : ℕ → F, ∀ k, Good k (α k) ∧
      δ (α k) = Polynomial.C (Polynomial.C (if k = 0 then (1 : ℚ) else 0)) + α k + δ (Rform α k) ∧
      PowerSeries.constantCoeff (ev (α k)) = 0 := by
  sorry

/-- `Rfam c k` only depends on the columns `c j`, `j < k`. -/
theorem Rfam_congr (c c' : ℕ → PowerSeries ℚ) (k : ℕ) (h : ∀ j < k, c j = c' j) :
    Rfam c k = Rfam c' k := by
  have h1 : ∀ m, ∑ j ∈ Finset.range k, Polynomial.C (hdPS m (c j)) * Polynomial.X ^ j =
      ∑ j ∈ Finset.range k, Polynomial.C (hdPS m (c' j)) * Polynomial.X ^ j := fun m =>
    Finset.sum_congr rfl (fun j hj => by rw [h j (Finset.mem_range.mp hj)])
  have h2 : ∑ j ∈ Finset.range k, Polynomial.C (c j) * Polynomial.X ^ j =
      ∑ j ∈ Finset.range k, Polynomial.C (c' j) * Polynomial.X ^ j :=
    Finset.sum_congr rfl (fun j hj => by rw [h j (Finset.mem_range.mp hj)])
  simp only [Rfam, h1, h2]

/-- L7 (identification, from L3, L4, L8a, L9 by strong induction). -/
theorem L7_identify (α : ℕ → F) (hα : ∀ k, Good k (α k) ∧
      δ (α k) = Polynomial.C (Polynomial.C (if k = 0 then (1 : ℚ) else 0)) + α k + δ (Rform α k) ∧
      PowerSeries.constantCoeff (ev (α k)) = 0) (k : ℕ) : col k = ev (α k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨_, hδ, h0⟩ := hα k
    have hR : Rfam (fun j => ev (α j)) k = Rfam col k :=
      Rfam_congr _ _ k (fun j hj => (ih j hj).symm)
    have hC : ∀ c : ℚ, ev (Polynomial.C (Polynomial.C c)) = PowerSeries.C c := by
      intro c
      show Polynomial.eval₂ Polynomial.coeToPowerSeries.ringHom (PowerSeries.exp ℚ)
        (Polynomial.C (Polynomial.C c)) = PowerSeries.C c
      rw [Polynomial.eval₂_C, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
    have e1 := L8a_ev_δ (α k)
    rw [hδ, map_add, map_add, hC, L8a_ev_δ, L9_ev_R, hR] at e1
    obtain ⟨hf, hf0⟩ := L3_ode k
    exact L4_unique _ _ _ _ hf e1.symm hf0 h0

/-! ## Group D: Borel/Laplace transfer -/

/-- T1: `n! [x^n] (e^(i x) x^m)` has o.g.f. `m! x^m / (1 - i x)^(m+1)`. -/
theorem T1_borel_term (i m : ℕ) :
    Borel (PowerSeries.exp ℚ ^ i * PowerSeries.X ^ m) * (1 - (i : ℚ) • PowerSeries.X) ^ (m + 1) =
      (Nat.factorial m : ℚ) • PowerSeries.X ^ m := by
  sorry

/-- T2: `Borel` is additive and `ℚ`-linear. -/
theorem T2_borel_add (f g : PowerSeries ℚ) : Borel (f + g) = Borel f + Borel g := by
  sorry

theorem T2_borel_smul (c : ℚ) (f : PowerSeries ℚ) : Borel (c • f) = c • Borel f := by
  sorry

/-- T4 (degree count): for a `Good k` shape, `Borel (ev α) * Dk k` is a polynomial of exact
degree `(k+1)^2` (the constant part `-1` contributes `-Dk k`, the rest has lower degree). -/
theorem T4_degree (k : ℕ) (α : F) (hα : Good k α) :
    ∃ N : Polynomial ℚ, Borel (ev α) * Dk k = (N : PowerSeries ℚ) ∧ N.natDegree = (k + 1) ^ 2 := by
  sorry

/-- T5: dividing out `X^(k+1)`. -/
theorem T5_divide (k : ℕ) (N : Polynomial ℚ) (hN : N.natDegree = (k + 1) ^ 2)
    (h0 : ∀ n, n ≤ k → N.coeff n = 0) :
    ∃ P : Polynomial ℚ, P.natDegree = k * (k + 1) ∧ N = P * Polynomial.X ^ (k + 1) := by
  sorry

/-- T6: low coefficients survive multiplication by `Dk k` (no division). -/
theorem T6_low (k : ℕ) (f : PowerSeries ℚ) (h0 : ∀ n, n ≤ k → PowerSeries.coeff n f = 0) :
    ∀ n, n ≤ k → PowerSeries.coeff n (Borel f * Dk k) = 0 := by
  sorry

/-- T3 (assembly of the transfer), from T4, T5, T6. -/
theorem T3_transfer (k : ℕ) (α : F) (hα : Good k α)
    (h0 : ∀ n, n ≤ k → PowerSeries.coeff n (ev α) = 0) :
    ∃ P : Polynomial ℚ, P.natDegree = k * (k + 1) ∧
      Borel (ev α) * Dk k = (P : PowerSeries ℚ) * PowerSeries.X ^ (k + 1) := by
  obtain ⟨N, hN, hdeg⟩ := T4_degree k α hα
  have hlow : ∀ n, n ≤ k → N.coeff n = 0 := by
    intro n hn
    have := T6_low k (ev α) h0 n hn
    rw [hN, Polynomial.coeff_coe] at this
    exact this
  obtain ⟨P, hP, hNP⟩ := T5_divide k N hdeg hlow
  refine ⟨P, hP, ?_⟩
  rw [hN, hNP, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]

end

end OMA.A277410Aux

open OMA.S_oeis_a277410 in
theorem OMA.solution : type_of% @OMA.S_oeis_a277410.main := by
  intro k
  obtain ⟨α, hα⟩ := OMA.A277410Aux.L5_formal
  have hcol := OMA.A277410Aux.L7_identify α hα k
  have hsupp : ∀ n, n ≤ k → PowerSeries.coeff n (OMA.A277410Aux.ev (α k)) = 0 := by
    intro n hn
    rw [← hcol]
    simp only [OMA.A277410Aux.col, PowerSeries.coeff_mk]
    exact OMA.A277410Aux.L1_support n k hn
  obtain ⟨P, hP, hPeq⟩ := OMA.A277410Aux.T3_transfer k (α k) (hα k).1 hsupp
  refine ⟨P, hP, ?_⟩
  have hB : PowerSeries.mk (fun n => T n k) = OMA.A277410Aux.Borel (OMA.A277410Aux.ev (α k)) := by
    rw [← hcol]
    ext n
    simp only [OMA.A277410Aux.Borel, OMA.A277410Aux.col, PowerSeries.coeff_mk, T,
      OMA.A277410Aux.a]
  rw [hB]
  exact hPeq
