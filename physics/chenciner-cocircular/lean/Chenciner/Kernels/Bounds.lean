/-
Blueprint §C, items C12, C14–C17: comparison `A ≤ B`, the identities (12), decay bounds (13),
summability of lattice samples, the telescoping sums, and the bounds on `U(1)` and `D`.
-/
import Chenciner.Kernels.Shape
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory Set Filter Topology

namespace Chenciner.Kernels

/-- **C12.** `A ≤ B`. -/
theorem AK_le_BK {L t : ℝ} (hL : 0 < L) (ht : 0 < t) : AK L t ≤ BK L t :=
  laplace_mono ((good_wL L).mul good_pA) ((good_wL L).mul good_pB)
    (fun _ hs => mul_le_mul_of_nonneg_left (pA_le_pB hs.le) (wL_bounds hL hs).1.le) ht

/-! ### C17 -/

theorem kK_shift (L t : ℝ) :
    kK L (t + 1) = laplace (fun s => wL L s * Real.exp (-(s * 1))) t :=
  (laplace_shift (wL L) 1 t).symm

theorem UK_shift (L t : ℝ) :
    UK L (t + 1) = laplace (fun s => s * wL L s * Real.exp (-(s * 1))) t :=
  (laplace_shift (fun s => s * wL L s) 1 t).symm

/-- **C17.** `A = C - U(·+1)`, `B = U - C` with `C(t) = k(t) - k(t+1)` (paper (12)). -/
theorem AK_eq {L t : ℝ} (_hL : 0 < L) (ht : 0 < t) :
    AK L t = kK L t - kK L (t + 1) - UK L (t + 1) := by
  have g1 := (good_wL L).mul (good_exp zero_le_one)
  have g2 := (good_id.mul (good_wL L)).mul (good_exp zero_le_one)
  rw [kK_shift, UK_shift]
  unfold kK
  rw [← laplace_sub (good_wL L) g1 ht, ← laplace_sub ((good_wL L).sub g1) g2 ht]
  exact laplace_congr (fun s _ => by unfold pA; rw [mul_one]; ring) t

theorem BK_eq {L t : ℝ} (_hL : 0 < L) (ht : 0 < t) :
    BK L t = UK L t - (kK L t - kK L (t + 1)) := by
  have g1 := (good_wL L).mul (good_exp zero_le_one)
  rw [kK_shift]
  unfold kK UK
  rw [← laplace_sub (good_wL L) g1 ht, ← laplace_sub (good_id.mul (good_wL L))
    ((good_wL L).sub g1) ht]
  exact laplace_congr (fun s _ => by unfold pB; rw [mul_one]; ring) t

/-! ### C14 -/

theorem kK_nonneg {L t : ℝ} (hL : 0 < L) : 0 ≤ kK L t :=
  laplace_nonneg (fun _ hs => (wL_bounds hL hs).1.le) t

theorem UK_nonneg {L t : ℝ} (hL : 0 < L) : 0 ≤ UK L t :=
  laplace_nonneg (fun _ hs => mul_nonneg hs.le (wL_bounds hL hs).1.le) t

theorem kK_le {L t : ℝ} (hL : 0 < L) (ht : 0 < t) : kK L t ≤ L / (2 * t ^ 2) := by
  have h := laplace_mono (good_wL L) ((good_id.pow 1).const_mul (L / 2)) (fun s hs => by
    have := (wL_bounds hL hs).2.2
    simp only [pow_one]; linarith) ht
  rw [laplace_const_mul, laplace_pow 1 ht] at h
  calc kK L t ≤ L / 2 * (((Nat.factorial 1 : ℕ) : ℝ) / t ^ (1 + 1)) := h
    _ = L / (2 * t ^ 2) := by
        simp only [Nat.factorial]; norm_num; field_simp

theorem UK_le {L t : ℝ} (hL : 0 < L) (ht : 0 < t) : UK L t ≤ 1 / t ^ 2 := by
  have h := laplace_mono (good_id.mul (good_wL L)) (good_id.pow 1) (fun s hs => by
    have := (wL_bounds hL hs).2.1
    simp only [pow_one]; nlinarith) ht
  rw [laplace_pow 1 ht] at h
  calc UK L t ≤ ((Nat.factorial 1 : ℕ) : ℝ) / t ^ (1 + 1) := h
    _ = 1 / t ^ 2 := by simp only [Nat.factorial]; norm_num

theorem AK_le_AInf {L t : ℝ} (hL : 0 < L) (ht : 0 < t) : AK L t ≤ AInf t := by
  rw [← laplace_pA ht]
  exact laplace_mono ((good_wL L).mul good_pA) good_pA (fun s hs => by
    have := (wL_bounds hL hs).2.1
    have := pA_pos hs
    nlinarith) ht

theorem BK_le_BInf {L t : ℝ} (hL : 0 < L) (ht : 0 < t) : BK L t ≤ BInf t := by
  rw [← laplace_pB ht]
  exact laplace_mono ((good_wL L).mul good_pB) good_pB (fun s hs => by
    have := (wL_bounds hL hs).2.1
    have := pB_pos hs
    nlinarith) ht

/-- **C14.** Decay bounds (paper (13) and Section 6). -/
theorem kernel_bounds {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    kK L t ≤ L / (2 * t ^ 2) ∧ UK L t ≤ 1 / t ^ 2 ∧ AK L t ≤ AInf t ∧ BK L t ≤ BInf t ∧
      0 ≤ kK L t ∧ 0 ≤ UK L t :=
  ⟨kK_le hL ht, UK_le hL ht, AK_le_AInf hL ht, BK_le_BInf hL ht, kK_nonneg hL, UK_nonneg hL⟩

theorem AInf_le_inv_cube {t : ℝ} (ht : 0 < t) : AInf t ≤ 1 / t ^ 3 := by
  unfold AInf
  refine one_div_le_one_div_of_le (by positivity) ?_
  nlinarith [pow_pos ht 2, pow_pos ht 3]

theorem BInf_le_inv_cube {t : ℝ} (ht : 0 < t) : BInf t ≤ 1 / t ^ 3 := by
  unfold BInf
  refine one_div_le_one_div_of_le (by positivity) ?_
  nlinarith [pow_pos ht 2, pow_pos ht 3]

theorem summable_inv_cube {d : ℝ} (hd : 0 < d) :
    Summable (fun j : ℕ => 1 / (((j : ℝ) + 1) * d) ^ 3) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h2 := ((summable_nat_add_iff 1).mpr h).mul_left (1 / d ^ 3)
  refine h2.congr fun j => ?_
  push_cast
  field_simp

theorem lattice_pos {d : ℝ} (hd : 0 < d) (j : ℕ) : 0 < ((j : ℝ) + 1) * d := by positivity

theorem summable_AK {L d : ℝ} (hL : 0 < L) (hd : 0 < d) :
    Summable (fun j : ℕ => AK L (((j : ℝ) + 1) * d)) :=
  Summable.of_nonneg_of_le (fun j => (AK_shape hL).2.2 _ (lattice_pos hd j))
    (fun j => (AK_le_AInf hL (lattice_pos hd j)).trans (AInf_le_inv_cube (lattice_pos hd j)))
    (summable_inv_cube hd)

theorem summable_BK {L d : ℝ} (hL : 0 < L) (hd : 0 < d) :
    Summable (fun j : ℕ => BK L (((j : ℝ) + 1) * d)) :=
  Summable.of_nonneg_of_le (fun j => (BK_shape hL).2.2 _ (lattice_pos hd j))
    (fun j => (BK_le_BInf hL (lattice_pos hd j)).trans (BInf_le_inv_cube (lattice_pos hd j)))
    (summable_inv_cube hd)

theorem summable_AK_one {L : ℝ} (hL : 0 < L) : Summable (fun j : ℕ => AK L ((j : ℝ) + 1)) := by
  simpa using summable_AK hL one_pos

theorem summable_BK_one {L : ℝ} (hL : 0 < L) : Summable (fun j : ℕ => BK L ((j : ℝ) + 1)) := by
  simpa using summable_BK hL one_pos

/-- **C14b.** Summability of lattice samples. -/
theorem summable_gK {L d : ℝ} (hL : 0 < L) (hd : 0 < d) :
    Summable (fun j : ℕ => gK L (((j : ℝ) + 1) * d)) :=
  Summable.of_nonneg_of_le (fun j => (gK_shape hL).2.2 _ (lattice_pos hd j))
    (fun j => by
      have := (AK_shape hL).2.2 _ (lattice_pos hd j)
      unfold gK; linarith)
    (summable_BK hL hd)

theorem summable_fK {L : ℝ} (hL : 0 < L) : Summable (fun j : ℕ => fK L ((j : ℝ) + 1)) :=
  (summable_AK_one hL).sub ((summable_BK_one hL).div_const 4)

theorem summable_gInf {d : ℝ} (hd : 0 < d) : Summable (fun j : ℕ => gInf (((j : ℝ) + 1) * d)) :=
  Summable.of_nonneg_of_le (fun j => (gInf_pos (lattice_pos hd j)).le)
    (fun j => gInf_le_inv_cube (lattice_pos hd j)) (summable_inv_cube hd)

/-! ### C15 -/

/-- **C15.** Telescoping: `∑_{j ≥ 1} (A + B)(j) = U(1)` (paper, Section 8). -/
theorem tsum_AK_add_BK {L : ℝ} (hL : 0 < L) :
    Summable (fun j : ℕ => AK L ((j : ℝ) + 1)) ∧ Summable (fun j : ℕ => BK L ((j : ℝ) + 1)) ∧
      ∑' j : ℕ, AK L ((j : ℝ) + 1) + ∑' j : ℕ, BK L ((j : ℝ) + 1) = UK L 1 := by
  have hA := summable_AK_one hL
  have hB := summable_BK_one hL
  refine ⟨hA, hB, ?_⟩
  rw [← hA.tsum_add hB]
  have hs := (hA.add hB).hasSum.tendsto_sum_nat
  have hpart : ∀ n : ℕ, ∑ j ∈ Finset.range n, (AK L ((j : ℝ) + 1) + BK L ((j : ℝ) + 1))
      = UK L 1 - UK L ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [Finset.sum_range_succ, ih, AK_eq hL hn, BK_eq hL hn]
      push_cast
      ring
  have h0 : Tendsto (fun n : ℕ => UK L ((n : ℝ) + 1)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => UK_nonneg hL) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine (UK_le hL hn).trans (one_div_le_one_div_of_le hn ?_)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hlim : Tendsto (fun n : ℕ => UK L 1 - UK L ((n : ℝ) + 1)) atTop (𝓝 (UK L 1)) := by
    simpa using (tendsto_const_nhds (x := UK L 1)).sub h0
  exact tendsto_nhds_unique (hs.congr hpart) hlim

/-- (paper (32)) `∑ f_L(j) + ∑ g_L(j) = (3/4) U(1)`. -/
theorem tsum_fK_add_gK {L : ℝ} (hL : 0 < L) :
    ∑' j : ℕ, fK L ((j : ℝ) + 1) + ∑' j : ℕ, gK L ((j : ℝ) + 1) = 3 / 4 * UK L 1 := by
  obtain ⟨hA, hB, h⟩ := tsum_AK_add_BK hL
  have hf : ∑' j : ℕ, fK L ((j : ℝ) + 1)
      = ∑' j : ℕ, AK L ((j : ℝ) + 1) - (∑' j : ℕ, BK L ((j : ℝ) + 1)) / 4 := by
    unfold fK
    rw [hA.tsum_sub (hB.div_const 4), tsum_div_const]
  have hg : ∑' j : ℕ, gK L ((j : ℝ) + 1)
      = ∑' j : ℕ, BK L ((j : ℝ) + 1) - (∑' j : ℕ, AK L ((j : ℝ) + 1)) / 4 := by
    unfold gK
    rw [hB.tsum_sub (hA.div_const 4), tsum_div_const]
  rw [hf, hg]
  linarith

/-! ### C16 -/

/-- `1 - tanh x = 2 e^{-2x} / (1 + e^{-2x})`. -/
theorem one_sub_tanh (x : ℝ) :
    1 - Real.tanh x = 2 * Real.exp (-(2 * x)) / (1 + Real.exp (-(2 * x))) := by
  have ha := Real.exp_pos x
  have hb := Real.exp_pos (-x)
  have hab : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : 1 - Real.tanh x = 2 * Real.exp (-x) / (Real.exp x + Real.exp (-x)) := by
    rw [Real.tanh_eq]; field_simp; ring
  rw [h1, h2, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-2 * Real.exp (-x)) * hab

theorem one_sub_two_exp_le_tanh (x : ℝ) : 1 - 2 * Real.exp (-(2 * x)) ≤ Real.tanh x := by
  have h := one_sub_tanh x
  have he := Real.exp_pos (-(2 * x))
  have : 2 * Real.exp (-(2 * x)) / (1 + Real.exp (-(2 * x))) ≤ 2 * Real.exp (-(2 * x)) :=
    div_le_self (by positivity) (by linarith)
  linarith

/-- **C16.** `7/9 ≤ U(1) ≤ 1` for `L ≥ 2` (paper (24), (35), (37)). -/
theorem UK_one_bounds {L : ℝ} (hL : 2 ≤ L) : 7 / 9 ≤ UK L 1 ∧ UK L 1 ≤ 1 := by
  have hL0 : 0 < L := by linarith
  refine ⟨?_, by simpa using UK_le hL0 one_pos⟩
  have hgood : Good (fun s => 1 * mexp 1 0 s + (-2) * mexp 1 2 s + 0 * mexp 0 0 s) :=
    (((good_mexp 1 le_rfl).const_mul 1).add ((good_mexp 1 zero_le_two).const_mul (-2))).add
      ((good_mexp 0 le_rfl).const_mul 0)
  have h := laplace_mono hgood (good_id.mul (good_wL L)) (fun s hs => by
    have h1 := one_sub_two_exp_le_tanh (L * s / 2)
    have h2 : Real.exp (-(2 * (L * s / 2))) ≤ Real.exp (-(s * 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h3 : 1 - 2 * Real.exp (-(s * 2)) ≤ wL L s := by unfold wL; linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hs.le
    simp only [mexp, pow_one, mul_zero, neg_zero, Real.exp_zero]
    linarith) one_pos
  rw [laplace_three _ _ _ _ _ _ le_rfl zero_le_two le_rfl one_pos] at h
  have e : (1 : ℝ) * (((Nat.factorial 1 : ℕ) : ℝ) / (1 + 0) ^ (1 + 1))
      + -2 * (((Nat.factorial 1 : ℕ) : ℝ) / (1 + 2) ^ (1 + 1))
      + 0 * (((Nat.factorial 0 : ℕ) : ℝ) / (1 + 0) ^ (0 + 1)) = 7 / 9 := by
    simp only [Nat.factorial]; norm_num
  rw [e] at h
  exact h

/-- `∫_0^∞ (1 - w) ds = 2 log 2 / L`, with integrability. -/
theorem integral_one_sub_wL {L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun s => 1 - wL L s) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (1 - wL L s) = 2 * Real.log 2 / L := by
  set g : ℝ → ℝ := fun s => -(2 / L) * Real.log (1 + Real.exp (-(L * s))) with hg
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (1 - wL L x) x := by
    intro x _
    have hpos : 0 < 1 + Real.exp (-(L * x)) := by positivity
    have h1 : HasDerivAt (fun s : ℝ => 1 + Real.exp (-(L * s)))
        (Real.exp (-(L * x)) * -(L * 1)) x :=
      (((hasDerivAt_id' x).const_mul L).neg.exp).const_add 1
    have h2 := (h1.log hpos.ne').const_mul (-(2 / L))
    refine h2.congr_deriv ?_
    have e : wL L x = Real.tanh (L * x / 2) := rfl
    have e2 : -(2 * (L * x / 2)) = -(L * x) := by ring
    have h3 := one_sub_tanh (L * x / 2)
    rw [e2] at h3
    rw [e, h3]
    field_simp
  have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ 1 - wL L x := fun x _ => by
    have : wL L x < 1 := Real.tanh_lt_one _
    linarith
  have htend : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (-(L * s))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hL)
    have h2 : Tendsto (fun s : ℝ => 1 + Real.exp (-(L * s))) atTop (𝓝 (1 + 0)) :=
      h1.const_add 1
    have h3 := ((Real.continuousAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).tendsto.comp h2).const_mul
      (-(2 / L))
    rw [add_zero, Real.log_one, mul_zero] at h3
    exact h3
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
  simp only [hg, mul_zero, neg_zero, Real.exp_zero]
  norm_num
  ring

/-- `D ≥ 1` (paper (35)). -/
theorem one_le_DK {L : ℝ} (hL : 0 < L) : 1 ≤ DK L := by
  obtain ⟨hint, hval⟩ := integral_one_sub_wL hL
  have h1 : laplace (fun s : ℝ => s ^ 0) 1 = 1 := by
    rw [laplace_pow 0 one_pos]; simp
  have hsub := laplace_sub (good_id.pow 0) (good_wL L) one_pos
  have hle : laplace (fun s => s ^ 0 - wL L s) 1 ≤ ∫ s in Ioi (0 : ℝ), (1 - wL L s) := by
    unfold laplace
    refine setIntegral_mono_on (((good_id.pow 0).sub (good_wL L)).integrable one_pos) hint
      measurableSet_Ioi fun s hs => ?_
    have h0 : 0 ≤ 1 - wL L s := by
      have : wL L s < 1 := Real.tanh_lt_one _
      linarith
    have he : Real.exp (-(s * 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : (0 : ℝ) < s := hs
      linarith)
    have he0 : 0 < Real.exp (-(s * 1)) := Real.exp_pos _
    simp only [pow_zero]
    nlinarith
  unfold DK Sself kK
  rw [hsub, h1, hval] at hle
  linarith

end Chenciner.Kernels
