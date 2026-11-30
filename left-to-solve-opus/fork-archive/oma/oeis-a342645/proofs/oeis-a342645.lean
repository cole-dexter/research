import OMAStatements.S_oeis_a342645

namespace A342645Aux
open Polynomial OMA.S_oeis_a342645

/-- c r = coeff (m - r) (euler m * logTail m ^ r). -/
noncomputable def c (m r : ℕ) : ℚ := (euler m * logTail m ^ r).coeff (m - r)

noncomputable def S (m : ℕ) : ℚ[X] :=
  ∑ r ∈ Finset.range (m + 1),
    C (c m r / (r.factorial : ℚ)) * (descPochhammer ℚ r).comp (X - C (m : ℚ))

noncomputable def P (m : ℕ) : ℚ[X] := descPochhammer ℚ m * S m

theorem coeff_formula (m N : ℕ) :
    (euler m * (1 + X * logTail m) ^ N).coeff m =
      ∑ r ∈ Finset.range (m + 1), (N.choose r : ℚ) * c m r := by
  rw [add_comm, add_pow, Finset.mul_sum, finsetSum_coeff]
  simp only [one_pow, mul_one]
  have key : ∀ r, (euler m * ((X * logTail m) ^ r * (N.choose r : ℚ[X]))).coeff m =
      if r ≤ m then (N.choose r : ℚ) * c m r else 0 := by
    intro r
    rw [mul_pow, show euler m * (X ^ r * logTail m ^ r * (N.choose r : ℚ[X])) =
      C (N.choose r : ℚ) * (X ^ r * (euler m * logTail m ^ r)) by
        rw [← Polynomial.C_eq_natCast]; ring]
    rw [coeff_C_mul, coeff_X_pow_mul']
    unfold c
    split_ifs <;> simp
  simp only [key]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  -- both sides: sum over r ≤ min N m with choose vanishing beyond N
  have h1 : ∀ r ∈ Finset.range (m + 1), r ∉ (Finset.range (N + 1)).filter (fun r => r ≤ m) →
      (N.choose r : ℚ) * c m r = 0 := by
    intro r hr hnot
    simp only [Finset.mem_filter, Finset.mem_range, not_and, not_le] at hnot hr
    have : N < r := by
      by_contra h
      have := hnot (by omega)
      omega
    rw [Nat.choose_eq_zero_of_lt this]; simp
  rw [← Finset.sum_subset (fun r hr => by
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega) h1]

theorem evalP (m n : ℕ) (hn : m ≤ n) : (P m).eval (n : ℚ) = triangle n (n - m) := by
  unfold triangle P S
  rw [if_pos (by omega), show n - (n - m) = m by omega, coeff_formula, eval_mul,
    descPochhammer_eval_eq_descFactorial, eval_finsetSum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_C,
    show (n : ℚ) - m = ((n - m : ℕ) : ℚ) by push_cast [Nat.cast_sub hn]; ring,
    descPochhammer_eval_eq_descFactorial, Nat.choose_eq_descFactorial_div_factorial,
    Nat.cast_div (Nat.factorial_dvd_descFactorial _ _) (by positivity)]
  field_simp

theorem natDeg_term (m r : ℕ) : ((descPochhammer ℚ r).comp (X - C (m : ℚ))).natDegree = r := by
  rw [natDegree_comp, descPochhammer_natDegree, natDegree_X_sub_C, mul_one]

theorem lc_term (m r : ℕ) : ((descPochhammer ℚ r).comp (X - C (m : ℚ))).leadingCoeff = 1 := by
  rw [leadingCoeff_comp (by rw [natDegree_X_sub_C]; norm_num), (monic_descPochhammer ℚ r).leadingCoeff,
    leadingCoeff_X_sub_C, one_pow, one_mul]

theorem cm (m : ℕ) : c m m = ((2 : ℚ) ^ m)⁻¹ := by
  unfold c
  rw [Nat.sub_self, coeff_zero_eq_eval_zero, eval_mul, eval_pow]
  have hE : (euler m).eval 0 = 1 := by
    unfold euler; rw [eval_prod]; simp
  have hL : (logTail m).eval 0 = 1 / 2 := by
    unfold logTail
    rw [eval_finsetSum, Finset.sum_range_succ']
    simp
  rw [hE, hL]; simp

theorem rest_deg (m : ℕ) :
    (∑ r ∈ Finset.range m,
      C (c m r / (r.factorial : ℚ)) * (descPochhammer ℚ r).comp (X - C (m : ℚ))).degree < m := by
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro r hr
  rw [Finset.mem_range] at hr
  refine lt_of_le_of_lt degree_le_natDegree ?_
  exact_mod_cast (natDegree_C_mul_le _ _).trans_lt (by rw [natDeg_term]; exact hr)

theorem top_ne (m : ℕ) : c m m / (m.factorial : ℚ) ≠ 0 := by
  rw [cm]; positivity

theorem S_split (m : ℕ) : S m = C (c m m / (m.factorial : ℚ)) * (descPochhammer ℚ m).comp (X - C (m : ℚ)) +
    ∑ r ∈ Finset.range m,
      C (c m r / (r.factorial : ℚ)) * (descPochhammer ℚ r).comp (X - C (m : ℚ)) := by
  unfold S; rw [Finset.sum_range_succ, add_comm]

theorem top_deg (m : ℕ) :
    (C (c m m / (m.factorial : ℚ)) * (descPochhammer ℚ m).comp (X - C (m : ℚ))).degree = m := by
  rw [degree_C_mul (top_ne m), degree_eq_natDegree, natDeg_term]
  intro h
  have := lc_term m m
  rw [h, leadingCoeff_zero] at this
  exact zero_ne_one this

theorem S_natDeg (m : ℕ) : (S m).natDegree = m := by
  rw [S_split, natDegree_add_eq_left_of_degree_lt (by rw [top_deg]; exact rest_deg m),
    natDegree_C_mul (top_ne m), natDeg_term]

theorem S_lc (m : ℕ) : (S m).leadingCoeff = ((2 : ℚ) ^ m * (m.factorial : ℚ))⁻¹ := by
  rw [S_split, leadingCoeff_add_of_degree_lt' (by rw [top_deg]; exact rest_deg m),
    leadingCoeff_mul, leadingCoeff_C, lc_term, cm]
  field_simp

end A342645Aux

open OMA.S_oeis_a342645 in
theorem OMA.solution : type_of% @OMA.S_oeis_a342645.main := by
  intro m
  refine ⟨A342645Aux.P m, ?_, ?_, fun n hn => A342645Aux.evalP m n hn⟩
  · unfold A342645Aux.P
    have hS : A342645Aux.S m ≠ 0 := by
      intro h; have := A342645Aux.S_lc m; rw [h, Polynomial.leadingCoeff_zero] at this
      have : ((2 : ℚ) ^ m * (m.factorial : ℚ))⁻¹ ≠ 0 := by positivity
      tauto
    rw [Polynomial.natDegree_mul (monic_descPochhammer ℚ m).ne_zero hS, descPochhammer_natDegree,
      A342645Aux.S_natDeg]; ring
  · unfold A342645Aux.P
    rw [Polynomial.leadingCoeff_mul, (monic_descPochhammer ℚ m).leadingCoeff, one_mul, A342645Aux.S_lc]

-- The statement statements/oeis-a342645.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
