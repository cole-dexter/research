import OMAStatements.S_oeis_a345652

/-!
# OEIS A345652: `a(p)^2 ≡ 1 (mod p)` for the e.g.f. `exp(-1 + (1 + x) exp(-x))`

Write `F = (1 + x) e^{-x} - 1 = ∑ c(n) x^n / n!` with `c(0) = c(1) = 0` and
`c(n+1) = (-1)^n n`. The hypothesis `A' = (-x e^{-x}) A`, `A(0) = 1` forces
`[x^n] A = [x^n] ∑_{k ≤ N} F^k / k!` for all `n ≤ N`. The numbers `p! [x^p] F^k` are integers
divisible by `p` for `k ≥ 2` (a binomial convolution of integer sequences vanishing at `0`), and
`[x^p] F^p = 0` since `x^2 ∣ F`. Hence `(p-1)! (a(p) - c(p)) ≡ 0 (mod p)`, so
`a(p) ≡ c(p) = (-1)^(p-1) (p-1) (mod p)` and `a(p)^2 ≡ (p-1)^2 ≡ 1`.
-/

namespace OMA.A345652Proof

open PowerSeries

/-- Product of two exponential generating functions with integer coefficient sequences. -/
theorem coeff_mul_fact (U V : PowerSeries ℚ) (u v : ℕ → ℤ)
    (hU : ∀ n, coeff n U * (n.factorial : ℚ) = u n)
    (hV : ∀ n, coeff n V * (n.factorial : ℚ) = v n) (n : ℕ) :
    coeff n (U * V) * (n.factorial : ℚ) =
      ((∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, (n.choose q.1 : ℤ) * u q.1 * v q.2 : ℤ) : ℚ) := by
  rw [coeff_mul, Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl ?_
  rintro ⟨i, j⟩ hij
  have hn : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  subst hn
  have h := Nat.add_choose_mul_factorial_mul_factorial i j
  have hs : (i + j).choose i = (i + j).choose j := Nat.choose_symm_add
  rw [← hs] at h
  have h' : (((i + j).choose i : ℕ) : ℚ) * (i.factorial : ℚ) * (j.factorial : ℚ)
      = ((i + j).factorial : ℚ) := by exact_mod_cast h
  rw [← hU i, ← hV j, ← h']
  simp only
  ring

/-- A prime `p` divides the `p`-th term of a binomial convolution of two integer sequences
vanishing at `0`. -/
theorem prime_dvd_conv (u v : ℕ → ℤ) (hu : u 0 = 0) (hv : v 0 = 0) (p : ℕ) (hp : p.Prime) :
    (p : ℤ) ∣ ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p, (p.choose q.1 : ℤ) * u q.1 * v q.2 := by
  refine Finset.dvd_sum ?_
  rintro ⟨i, j⟩ hij
  have hn : i + j = p := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  simp only
  by_cases hi : i = 0
  · subst hi
    simp [hu]
  by_cases hj : j = 0
  · subst hj
    simp [hv]
  have hlt : i < p := by omega
  have hd : p ∣ p.choose i := hp.dvd_choose_self hi hlt
  have hd' : (p : ℤ) ∣ (p.choose i : ℤ) := by exact_mod_cast hd
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd' _) _

/-- The integer sequence of `F^(k+1)`, given the integer sequence `c` of `F`. -/
def W (c : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => c
  | k + 1 => fun n => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, (n.choose q.1 : ℤ) * W c k q.1 * c q.2

theorem W_spec (F : PowerSeries ℚ) (c : ℕ → ℤ)
    (hF : ∀ n, coeff n F * (n.factorial : ℚ) = c n) (k n : ℕ) :
    coeff n (F ^ (k + 1)) * (n.factorial : ℚ) = W c k n := by
  induction k generalizing n with
  | zero => simpa [W] using hF n
  | succ k ih =>
    rw [pow_succ, coeff_mul_fact (F ^ (k + 1)) F (W c k) c ih hF n]
    rfl

theorem W_zero (c : ℕ → ℤ) (hc : c 0 = 0) (k : ℕ) : W c k 0 = 0 := by
  cases k with
  | zero => simpa [W] using hc
  | succ k => simp [W, hc]

theorem W_prime (c : ℕ → ℤ) (hc : c 0 = 0) (k : ℕ) (p : ℕ) (hp : p.Prime) :
    (p : ℤ) ∣ W c (k + 1) p :=
  prime_dvd_conv (W c k) c (W_zero c hc k) hc p hp

/-- Truncated exponential of `F`. -/
noncomputable def T (F : PowerSeries ℚ) (N : ℕ) : PowerSeries ℚ :=
  ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℚ)⁻¹) • F ^ k

theorem T_const (F : PowerSeries ℚ) (h0 : coeff 0 F = 0) (N : ℕ) : coeff 0 (T F N) = 1 := by
  have hc : constantCoeff F = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact h0
  unfold T
  rw [map_sum, Finset.sum_range_succ']
  have : ∀ k ∈ Finset.range N,
      coeff 0 (((k + 1).factorial : ℚ)⁻¹ • F ^ (k + 1)) = 0 := by
    intro k _
    rw [coeff_smul, coeff_zero_eq_constantCoeff_apply, map_pow, hc]
    simp
  rw [Finset.sum_eq_zero this]
  simp

theorem T_deriv (F : PowerSeries ℚ) (N : ℕ) :
    derivative ℚ (T F (N + 1)) = derivative ℚ F * T F N := by
  unfold T
  rw [map_sum, Finset.sum_range_succ', Finset.mul_sum]
  have h0 : derivative ℚ (((0 : ℕ).factorial : ℚ)⁻¹ • F ^ 0) = 0 := by
    simp
  rw [h0, add_zero]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Derivation.map_smul, Derivation.leibniz_pow]
  have hk : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk0 : (k.factorial : ℚ) ≠ 0 := by positivity
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  rw [hk]
  simp only [Nat.add_sub_cancel, smul_eq_mul]
  rw [nsmul_eq_mul]
  ext n
  simp only [coeff_smul, smul_eq_mul]
  rw [show ((k + 1 : ℕ) : PowerSeries ℚ) = C ((k : ℚ) + 1) by simp]
  rw [mul_comm (derivative ℚ F) (((k.factorial : ℚ)⁻¹) • F ^ k)]
  rw [coeff_C_mul, smul_mul_assoc, coeff_smul]
  simp only [smul_eq_mul]
  field_simp

/-- Uniqueness: a solution of `A' = F' A`, `A(0) = 1` agrees with the truncated exponential
up to degree `N`. -/
theorem coeff_eq_T (F A : PowerSeries ℚ) (h0 : coeff 0 F = 0) (hA0 : coeff 0 A = 1)
    (hA : derivative ℚ A = derivative ℚ F * A) (N : ℕ) :
    ∀ n, n ≤ N → coeff n A = coeff n (T F N) := by
  induction N with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    rw [hA0, T_const F h0]
  | succ N ih =>
    intro n hn
    cases n with
    | zero => rw [hA0, T_const F h0]
    | succ m =>
      have h1 : coeff m (derivative ℚ A) = coeff m (derivative ℚ (T F (N + 1))) := by
        rw [hA, T_deriv, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl ?_
        rintro ⟨i, j⟩ hij
        have hn' : i + j = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        simp only
        rw [ih j (by omega)]
      rw [coeff_derivative, coeff_derivative] at h1
      have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
      exact mul_right_cancel₀ hm h1

/-- The coefficient sequence of `F = (1 + x) e^{-x} - 1`. -/
def c : ℕ → ℤ
  | 0 => 0
  | n + 1 => (-1) ^ n * (n : ℤ)

noncomputable def F : PowerSeries ℚ := PowerSeries.mk (fun n => (c n : ℚ) / (n.factorial : ℚ))

theorem F_spec (n : ℕ) : coeff n F * (n.factorial : ℚ) = c n := by
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  simp only [F, coeff_mk]
  field_simp

theorem F_deriv :
    derivative ℚ F =
      (-PowerSeries.X * PowerSeries.mk (fun n => (-1 : ℚ) ^ n / (Nat.factorial n : ℚ))) := by
  ext n
  rw [coeff_derivative]
  cases n with
  | zero => simp [F, c]
  | succ m =>
    rw [neg_mul, map_neg, coeff_succ_X_mul]
    simp only [F, coeff_mk, c]
    have h1 : (m.factorial : ℚ) ≠ 0 := by positivity
    have h2 : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
    have h3 : ((m + 1 + 1).factorial : ℚ) = ((m : ℚ) + 2) * ((m : ℚ) + 1) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have h4 : ((m : ℚ) + 2) ≠ 0 := by positivity
    have h5 : ((m : ℚ) + 1) ≠ 0 := by positivity
    rw [h3]
    push_cast
    field_simp
    ring

theorem F_pow_coeff (p : ℕ) (hp : 0 < p) : coeff p (F ^ p) = 0 := by
  have h2 : (X : PowerSeries ℚ) ^ 2 ∣ F := by
    rw [X_pow_dvd_iff]
    intro m hm
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> simp [F, c]
  have h3 : ((X : PowerSeries ℚ) ^ 2) ^ p ∣ F ^ p := pow_dvd_pow_of_dvd h2 p
  rw [← pow_mul, X_pow_dvd_iff] at h3
  exact h3 p (by omega)

theorem key (a : ℕ → ℤ) (ha0 : a 0 = 1)
    (hA : derivative ℚ (PowerSeries.mk (fun n => (a n : ℚ) / (Nat.factorial n : ℚ)))
      = (-PowerSeries.X * PowerSeries.mk (fun n => (-1 : ℚ) ^ n / (Nat.factorial n : ℚ)))
        * PowerSeries.mk (fun n => (a n : ℚ) / (Nat.factorial n : ℚ)))
    (q : ℕ) (hp : (q + 1).Prime) :
    ((q + 1 : ℕ) : ℤ) ∣ a (q + 1) - c (q + 1) := by
  set A : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ) / (Nat.factorial n : ℚ)) with hAdef
  have hF0 : coeff 0 F = 0 := by simp [F, c]
  have hA0 : coeff 0 A = 1 := by simp [hAdef, ha0]
  rw [← F_deriv] at hA
  have hT := coeff_eq_T F A hF0 hA0 hA (q + 1) (q + 1) le_rfl
  have hfp : ((q + 1).factorial : ℚ) ≠ 0 := by positivity
  -- a (q+1) as a rational sum
  have h1 : (a (q + 1) : ℚ) =
      ∑ j ∈ Finset.range q, (((j + 1).factorial : ℚ)⁻¹) * (W c j (q + 1) : ℚ) := by
    have e1 : (a (q + 1) : ℚ) = coeff (q + 1) A * ((q + 1).factorial : ℚ) := by
      simp only [hAdef, coeff_mk]
      field_simp
    rw [e1, hT]
    unfold T
    rw [map_sum, Finset.sum_mul, Finset.sum_range_succ', Finset.sum_range_succ]
    have z0 : coeff (q + 1) (((0 : ℕ).factorial : ℚ)⁻¹ • F ^ 0) * ((q + 1).factorial : ℚ) = 0 := by
      simp [coeff_one]
    have z1 : coeff (q + 1) (((q + 1).factorial : ℚ)⁻¹ • F ^ (q + 1))
        * ((q + 1).factorial : ℚ) = 0 := by
      rw [coeff_smul, F_pow_coeff (q + 1) (Nat.succ_pos q)]
      simp
    rw [z0, z1, add_zero, add_zero]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [coeff_smul, smul_eq_mul, mul_assoc, W_spec F c F_spec j (q + 1)]
  -- clear denominators
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, ∀ j, j + 1 ≤ q → (j + 1).factorial * m j = q.factorial :=
    ⟨fun j => q.factorial / (j + 1).factorial, fun j hjq =>
      Nat.mul_div_cancel' (Nat.factorial_dvd_factorial hjq)⟩
  have h2q : (q.factorial : ℚ) * (a (q + 1) : ℚ) =
      ∑ j ∈ Finset.range q, (m j : ℚ) * (W c j (q + 1) : ℚ) := by
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjq : j + 1 ≤ q := by
      have := Finset.mem_range.mp hj
      omega
    have hm' : ((j + 1).factorial : ℚ) * (m j : ℚ) = (q.factorial : ℚ) := by
      exact_mod_cast hm j hjq
    have hj0 : ((j + 1).factorial : ℚ) ≠ 0 := by positivity
    rw [← hm']
    field_simp
  have h2 : (q.factorial : ℤ) * a (q + 1) =
      ∑ j ∈ Finset.range q, (m j : ℤ) * W c j (q + 1) := by
    exact_mod_cast h2q
  -- split off the j = 0 term
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; exact absurd hp (by decide)
    · exact h
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  rw [Finset.sum_range_succ'] at h2
  have h3 : (((r + 1 + 1 : ℕ) : ℤ)) ∣
      ∑ j ∈ Finset.range r, (m (j + 1) : ℤ) * W c (j + 1) (r + 1 + 1) := by
    refine Finset.dvd_sum ?_
    intro j _
    exact Dvd.dvd.mul_left (W_prime c rfl j (r + 1 + 1) hp) _
  have h4 : (((r + 1 + 1 : ℕ) : ℤ)) ∣
      ((r + 1).factorial : ℤ) * (a (r + 1 + 1) - c (r + 1 + 1)) := by
    have e : ((r + 1).factorial : ℤ) * (a (r + 1 + 1) - c (r + 1 + 1)) =
        ∑ j ∈ Finset.range r, (m (j + 1) : ℤ) * W c (j + 1) (r + 1 + 1) := by
      have e0 : (m 0 : ℤ) = ((r + 1).factorial : ℤ) := by
        have := hm 0 (by omega)
        simp only [zero_add, Nat.factorial_one, one_mul] at this
        exact_mod_cast this
      have e1 : W c 0 (r + 1 + 1) = c (r + 1 + 1) := rfl
      rw [mul_sub, h2, e0, e1]
      ring
    rw [e]
    exact h3
  have hpi : Prime (((r + 1 + 1 : ℕ) : ℤ)) := Nat.prime_iff_prime_int.mp hp
  rcases hpi.dvd_or_dvd h4 with h | h
  · exfalso
    have h' : (r + 1 + 1) ∣ (r + 1).factorial := by exact_mod_cast h
    have := (hp.dvd_factorial).mp h'
    omega
  · exact h

end OMA.A345652Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a345652.main := by
  intro a ha0 hA p hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  have hk := OMA.A345652Proof.key a ha0 hA q hp
  have hmod : a (q + 1) ≡ OMA.A345652Proof.c (q + 1) [ZMOD ((q + 1 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have : OMA.A345652Proof.c (q + 1) - a (q + 1) = -(a (q + 1) - OMA.A345652Proof.c (q + 1)) := by
      ring
    rw [this]
    exact (dvd_neg).mpr hk
  have h2 := hmod.pow 2
  refine h2.trans ?_
  rw [Int.modEq_iff_dvd]
  refine ⟨-((q : ℤ) - 1), ?_⟩
  simp only [OMA.A345652Proof.c]
  have hs : ((-1 : ℤ) ^ q) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [mul_pow, hs]
  push_cast
  ring

-- Re-checked against the statement and the proof now on main (tools/check.sh: accepted; tools/prooflen.py: shorter, 7424 against 9712).
