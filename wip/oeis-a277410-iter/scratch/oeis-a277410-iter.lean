import OMAStatements.S_oeis_a277410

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
