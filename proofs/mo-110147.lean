import OMAStatements.S_mo_110147
namespace A110147Aux
open Filter Topology Finset

noncomputable def f (n : ℕ) : ℝ :=
  1 / ((4 * ((n : ℝ) + 1) - 1) * (4 * ((n : ℝ) + 1)) * (4 * ((n : ℝ) + 1) + 1))

lemma f_nonneg (n : ℕ) : 0 ≤ f n := by
  unfold f
  apply div_nonneg zero_le_one
  have h : (0:ℝ) ≤ n := Nat.cast_nonneg n
  apply mul_nonneg (mul_nonneg _ _) _ <;> linarith

lemma partial_sum (N : ℕ) : ∑ n ∈ range N, f n =
    (((harmonic (4 * N + 1) : ℚ) : ℝ) - ((harmonic (2 * N) : ℚ) : ℝ) / 2 -
      ((harmonic N : ℚ) : ℝ) / 2 - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    have e1 : 4 * (N + 1) + 1 = 4 * N + 1 + 1 + 1 + 1 + 1 := by ring
    have e2 : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [e1, e2, harmonic_succ (4 * N + 1 + 1 + 1 + 1), harmonic_succ (4 * N + 1 + 1 + 1),
      harmonic_succ (4 * N + 1 + 1), harmonic_succ (4 * N + 1), harmonic_succ (2 * N + 1),
      harmonic_succ (2 * N), harmonic_succ N]
    unfold f
    push_cast
    have h : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (4 * (N:ℝ) + 1 + 1) ≠ 0 := by positivity
    have h2 : (4 * (N:ℝ) + 1 + 1 + 1) ≠ 0 := by positivity
    have h3 : (4 * (N:ℝ) + 1 + 1 + 1 + 1) ≠ 0 := by positivity
    have h4 : (4 * (N:ℝ) + 1 + 1 + 1 + 1 + 1) ≠ 0 := by positivity
    have h5 : (2 * (N:ℝ) + 1) ≠ 0 := by positivity
    have h6 : (2 * (N:ℝ) + 1 + 1) ≠ 0 := by positivity
    have h7 : ((N:ℝ) + 1) ≠ 0 := by positivity
    have h8 : (4 * ((N:ℝ) + 1) - 1) ≠ 0 := by nlinarith
    field_simp
    ring

end A110147Aux

open A110147Aux Filter Topology in
open OMA.S_mo_110147 in
theorem OMA.solution : type_of% @OMA.S_mo_110147.main := by
  change HasSum f _
  rw [hasSum_iff_tendsto_nat_of_nonneg f_nonneg]
  simp_rw [partial_sum]
  have T := Real.tendsto_harmonic_sub_log_add_one
  have g4 : Tendsto (fun n : ℕ => 4 * n + 1) atTop atTop :=
    tendsto_atTop_atTop.2 (fun b => ⟨b, fun n hn => by omega⟩)
  have g2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_atTop.2 (fun b => ⟨b, fun n hn => by omega⟩)
  have hA := T.comp g4
  have hB := T.comp g2
  have hz : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hL1 : Tendsto (fun n : ℕ => Real.log (4 - 2 * (1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (Real.log (4 - 2 * 0))) :=
    ((Real.continuousAt_log (by norm_num)).tendsto).comp
      ((tendsto_const_nhds.sub (hz.const_mul 2)))
  have hL2 : Tendsto (fun n : ℕ => Real.log (2 - 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (Real.log (2 - 0))) :=
    ((Real.continuousAt_log (by norm_num)).tendsto).comp
      ((tendsto_const_nhds.sub hz))
  have hall := ((((hA.sub (hB.div_const 2)).sub (T.div_const 2)).add
    (hL1.sub (hL2.div_const 2))).sub_const 1).div_const 2
  have hval : (Real.eulerMascheroniConstant - Real.eulerMascheroniConstant / 2 -
      Real.eulerMascheroniConstant / 2 + (Real.log (4 - 2 * 0) - Real.log (2 - 0) / 2) - 1) / 2
      = 3 / 4 * Real.log 2 - 1 / 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    norm_num [this]; ring
  rw [hval] at hall
  refine hall.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp]
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have e1 : (4:ℝ) - 2 * (1 / ((n:ℝ) + 1)) = (((4 * n + 1 : ℕ) : ℝ) + 1) / ((n:ℝ) + 1) := by
    push_cast; field_simp; ring
  have e2 : (2:ℝ) - 1 / ((n:ℝ) + 1) = (((2 * n : ℕ) : ℝ) + 1) / ((n:ℝ) + 1) := by
    push_cast; field_simp; ring
  rw [e1, e2, Real.log_div (by positivity) hn.ne', Real.log_div (by positivity) hn.ne']
  ring
