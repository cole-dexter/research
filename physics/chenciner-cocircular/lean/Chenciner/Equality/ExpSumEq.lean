/-
Blueprint §G, items G1 and G3 (paper, Section 8, restructured through exponential sums):

* G1a `expSum_le`: `P(s) (e^s - 1) ≤ e^{sL} - 1`, where `P(s) = ∑_i q_i e^{s x_i}`;
* G1b/c: Tonelli for `𝓛_A` and for `∑_{j ≥ 1} A(j)`;
* G2 (re-derived here from the proved balance identity D10): at `b = 1`, `𝓛_A = ∑_{j≥1} A(j)`;
* G3 `expSum_eq`: at `b = 1`, `P(s) (e^s - 1) = e^{sL} - 1` for all `s > 0`.
-/
import Chenciner.Balance.Rows
import Chenciner.Quadrature.Corollaries
import Mathlib.MeasureTheory.Measure.OpenPos

open scoped BigOperators
open MeasureTheory Set

namespace Chenciner.Eq

open Chenciner.Bal

/-- Tonelli for a nonnegative Laplace density against a nonnegative discrete source. -/
theorem tsum_laplace {ι : Type*} [Countable ι] {ψ : ℝ → ℝ} (hψ : Kernels.Good ψ)
    (hψ0 : ∀ s, 0 < s → 0 ≤ ψ s) {t q : ι → ℝ} (ht : ∀ i, 0 < t i) (hq : ∀ i, 0 ≤ q i)
    (hsum : Summable (fun i => q i * laplace ψ (t i))) :
    ∑' i, q i * laplace ψ (t i)
      = ∫ s in Ioi (0 : ℝ), ψ s * ∑' i, q i * Real.exp (-(s * t i)) := by
  have hF_int : ∀ i, Integrable (fun s => q i * (ψ s * Real.exp (-(s * t i))))
      (volume.restrict (Ioi 0)) := fun i => (hψ.integrable (ht i)).const_mul (q i)
  have hval : ∀ i, ∫ s in Ioi (0 : ℝ), q i * (ψ s * Real.exp (-(s * t i)))
      = q i * laplace ψ (t i) := fun i => by
    unfold laplace; rw [integral_const_mul]
  have hnorm : ∀ i, ∫ s in Ioi (0 : ℝ), ‖q i * (ψ s * Real.exp (-(s * t i)))‖
      = q i * laplace ψ (t i) := by
    intro i
    rw [← hval i]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    exact Real.norm_of_nonneg
      (mul_nonneg (hq i) (mul_nonneg (hψ0 s hs) (Real.exp_pos _).le))
  have h := integral_tsum_of_summable_integral_norm hF_int (by simp only [hnorm]; exact hsum)
  simp only [hval] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only
  rw [← tsum_mul_left]
  exact tsum_congr fun i => by ring

/-- Geometric series: the exponential sum of the images `(m+1)L - a`, `m ≥ 0`. -/
theorem tsum_exp_lattice {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (a : ℝ) :
    ∑' m : ℕ, Real.exp (-(s * (((m : ℝ) + 1) * L - a)))
      = Real.exp (s * a) / (Real.exp (s * L) - 1) := by
  set r : ℝ := Real.exp (-(s * L)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    have : Real.exp (-(s * L)) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
    rwa [Real.exp_zero] at this
  have hterm : ∀ m : ℕ, Real.exp (-(s * (((m : ℝ) + 1) * L - a)))
      = Real.exp (s * a) * r * r ^ m := by
    intro m
    rw [hr, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  simp only [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
  have hE : Real.exp (s * L) = r⁻¹ := by rw [hr, Real.exp_neg, inv_inv]
  rw [hE]
  have h1 : 0 < 1 - r := by linarith
  have h2 : r⁻¹ - 1 ≠ 0 := by
    have : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
    linarith
  field_simp

variable {n : ℕ} (c : NormCfg n)

theorem summable_exp_left {s : ℝ} (hs : 0 < s) :
    Summable (fun p => c.srcQ p * Real.exp (-(s * c.leftT p))) :=
  (quadrature_exp one_pos c.sepSource_left hs).1

/-- The exponential sum of the left source is `P(s) / (e^{sL} - 1)`. -/
theorem tsum_exp_left {s : ℝ} (hs : 0 < s) :
    ∑' p, c.srcQ p * Real.exp (-(s * c.leftT p))
      = c.expSum s / (Real.exp (s * c.L) - 1) := by
  rw [(summable_exp_left c hs).tsum_prod, tsum_fintype]
  unfold NormCfg.expSum
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [NormCfg.srcQ, leftT_mk]
  rw [tsum_mul_left, tsum_exp_lattice hs c.L_pos, mul_div_assoc]

theorem exp_sub_one_pos {x : ℝ} (hx : 0 < x) : 0 < Real.exp x - 1 := by
  have := Real.add_one_lt_exp hx.ne'
  linarith

/-- **G1a.** `P(s) (e^s - 1) ≤ e^{sL} - 1` (B11 with `d = 1`). -/
theorem expSum_le {s : ℝ} (hs : 0 < s) :
    c.expSum s * (Real.exp s - 1) ≤ Real.exp (s * c.L) - 1 := by
  have h := (quadrature_exp one_pos c.sepSource_left hs).2
  rw [tsum_exp_left c hs, mul_one,
    div_le_div_iff₀ (exp_sub_one_pos (mul_pos hs c.L_pos)) (exp_sub_one_pos hs)] at h
  linarith

theorem wpA_nonneg {L s : ℝ} (hL : 0 < L) (hs : 0 < s) : 0 ≤ wL L s * pA s :=
  mul_nonneg (Kernels.wL_bounds hL hs).1.le (pA_pos hs).le

theorem good_wpA (L : ℝ) : Kernels.Good (fun s => wL L s * pA s) :=
  (Kernels.good_wL L).mul Kernels.good_pA

/-- **G1b.** Tonelli: `𝓛_A = ∫ w p_A · P(s)/(e^{sL} - 1) ds`. -/
theorem Lsum_AK_eq_integral :
    c.Lsum (AK c.L)
      = ∫ s in Ioi (0 : ℝ), wL c.L s * pA s * (c.expSum s / (Real.exp (s * c.L) - 1)) := by
  have h := tsum_laplace (good_wpA c.L) (fun s hs => wpA_nonneg c.L_pos hs)
    (t := c.leftT) (q := c.srcQ) (leftT_pos c) (fun p => (c.q_pos p.1).le)
    (summable_L c (dec_AK c.b_pos c.L_pos))
  have e : c.Lsum (AK c.L)
      = ∑' p, c.srcQ p * laplace (fun s => wL c.L s * pA s) (c.leftT p) := rfl
  rw [e, h]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  show _ * (∑' p, c.srcQ p * Real.exp (-(s * c.leftT p))) = _
  rw [tsum_exp_left c hs]

/-- **G1c.** Tonelli for the lattice: `∑_{j ≥ 1} A(j) = ∫ w p_A / (e^s - 1) ds`. -/
theorem tsum_AK_eq_integral {L : ℝ} (hL : 0 < L) :
    ∑' j : ℕ, AK L ((j : ℝ) + 1) = ∫ s in Ioi (0 : ℝ), wL L s * pA s * (1 / (Real.exp s - 1)) := by
  have h := tsum_laplace (good_wpA L) (fun s hs => wpA_nonneg hL hs)
    (t := fun j : ℕ => (j : ℝ) + 1) (q := fun _ => 1) (fun j => by positivity)
    (fun _ => zero_le_one) (by simpa [AK] using Kernels.summable_AK_one hL)
  have e : ∑' j : ℕ, AK L ((j : ℝ) + 1)
      = ∑' j : ℕ, 1 * laplace (fun s => wL L s * pA s) ((j : ℝ) + 1) := by
    simp only [one_mul]; rfl
  rw [e, h]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  simp only [one_mul]
  have := tsum_exp_lattice hs one_pos 0
  simp only [mul_one, sub_zero, mul_zero, Real.exp_zero] at this
  rw [this]

/-! ### G2 (from the proved D10) and G3 -/

theorem Lsum_AK_le_tsum : c.Lsum (AK c.L) ≤ ∑' j : ℕ, AK c.L ((j : ℝ) + 1) := by
  obtain ⟨hconv, hanti, hnn⟩ := Kernels.AK_shape c.L_pos
  obtain ⟨hsum, -, -⟩ := Kernels.tsum_AK_add_BK c.L_pos
  have hsub : Ici (1 : ℝ) ⊆ Ioi (0 : ℝ) := Ici_subset_Ioi.mpr one_pos
  have h := (quadrature_tsum one_pos c.sepSource_left (hconv.subset hsub (convex_Ici _))
    (hanti.mono hsub) (fun x hx => hnn x (lt_of_lt_of_le one_pos hx))
    (by simpa using hsum)).2
  simpa [NormCfg.Lsum] using h

theorem Rsum_BK_le_tsum (hb : c.b = 1) :
    c.Rsum (BK c.L) ≤ ∑' j : ℕ, BK c.L ((j : ℝ) + 1) := by
  obtain ⟨hconv, hanti, hnn⟩ := Kernels.BK_shape c.L_pos
  obtain ⟨-, hsum, -⟩ := Kernels.tsum_AK_add_BK c.L_pos
  have hsub : Ici (1 : ℝ) ⊆ Ioi (0 : ℝ) := Ici_subset_Ioi.mpr one_pos
  have hsrc := c.sepSource_right
  rw [hb] at hsrc
  have h := (quadrature_tsum one_pos hsrc (hconv.subset hsub (convex_Ici _))
    (hanti.mono hsub) (fun x hx => hnn x (lt_of_lt_of_le one_pos hx))
    (by simpa using hsum)).2
  simpa [NormCfg.Rsum] using h

/-- **G2.** At `b = 1` the quadrature bound for `A` is an equality (paper (42)). -/
theorem Lsum_AK_eq (hb : c.b = 1) : c.Lsum (AK c.L) = ∑' j : ℕ, AK c.L ((j : ℝ) + 1) := by
  have h1 := balance_AB c
  rw [hb, sub_self, zero_mul, add_zero] at h1
  obtain ⟨-, -, h2⟩ := Kernels.tsum_AK_add_BK (L := c.L) c.L_pos
  have h3 := Lsum_AK_le_tsum c
  have h4 := Rsum_BK_le_tsum c hb
  linarith

theorem continuous_expSum : Continuous c.expSum := by
  unfold NormCfg.expSum
  fun_prop

theorem continuousOn_lat (L : ℝ) :
    ContinuousOn (fun s => wL L s * pA s * (1 / (Real.exp s - 1))) (Ioi 0) := by
  refine (((Kernels.continuous_wL L).mul Kernels.good_pA.1).continuousOn).mul
    (continuousOn_const.div (Real.continuous_exp.sub continuous_const).continuousOn
      fun s hs => (exp_sub_one_pos hs).ne')

theorem continuousOn_src :
    ContinuousOn (fun s => wL c.L s * pA s * (c.expSum s / (Real.exp (s * c.L) - 1))) (Ioi 0) := by
  refine (((Kernels.continuous_wL c.L).mul Kernels.good_pA.1).continuousOn).mul
    ((continuous_expSum c).continuousOn.div
      ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).sub
        continuous_const).continuousOn
      fun s hs => (exp_sub_one_pos (mul_pos hs c.L_pos)).ne')

theorem lat_bound {L s : ℝ} (hL : 0 < L) (hs : 0 < s) :
    wL L s * pA s * (1 / (Real.exp s - 1)) ≤ Real.exp (-s) := by
  have he := exp_sub_one_pos hs
  obtain ⟨hw0, hw1, -⟩ := Kernels.wL_bounds hL hs
  have hp := pA_pos hs
  have hE : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  have hpa : pA s ≤ Real.exp (-s) * (Real.exp s - 1) := by
    unfold pA
    have := Real.exp_pos (-s)
    nlinarith
  rw [mul_one_div, div_le_iff₀ he]
  calc wL L s * pA s ≤ 1 * pA s := mul_le_mul_of_nonneg_right hw1.le hp.le
    _ = pA s := one_mul _
    _ ≤ _ := hpa

theorem src_le_lat {s : ℝ} (hs : 0 < s) :
    wL c.L s * pA s * (c.expSum s / (Real.exp (s * c.L) - 1))
      ≤ wL c.L s * pA s * (1 / (Real.exp s - 1)) := by
  refine mul_le_mul_of_nonneg_left ?_ (wpA_nonneg c.L_pos hs)
  rw [div_le_div_iff₀ (exp_sub_one_pos (mul_pos hs c.L_pos)) (exp_sub_one_pos hs)]
  linarith [expSum_le c hs]

theorem expSum_nonneg (s : ℝ) : 0 ≤ c.expSum s :=
  Finset.sum_nonneg fun i _ => mul_nonneg (c.q_pos i).le (Real.exp_pos _).le

theorem src_nonneg {s : ℝ} (hs : 0 < s) :
    0 ≤ wL c.L s * pA s * (c.expSum s / (Real.exp (s * c.L) - 1)) :=
  mul_nonneg (wpA_nonneg c.L_pos hs)
    (div_nonneg (expSum_nonneg c s) (exp_sub_one_pos (mul_pos hs c.L_pos)).le)

theorem integrableOn_lat {L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun s => wL L s * pA s * (1 / (Real.exp s - 1))) (Ioi 0) := by
  refine Period.integrableOn_of_bound (a := 1) (C := 1) one_pos
    ((continuousOn_lat L).aestronglyMeasurable measurableSet_Ioi) fun s hs => ?_
  have h0 : 0 ≤ wL L s * pA s * (1 / (Real.exp s - 1)) :=
    mul_nonneg (wpA_nonneg hL hs) (one_div_nonneg.mpr (exp_sub_one_pos hs).le)
  rw [abs_of_nonneg h0, mul_one, one_mul]
  have := lat_bound hL hs
  have he := Real.exp_pos (-s)
  nlinarith

theorem integrableOn_src :
    IntegrableOn (fun s => wL c.L s * pA s * (c.expSum s / (Real.exp (s * c.L) - 1))) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_lat c.L_pos)
    ((continuousOn_src c).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_))
  rw [Real.norm_of_nonneg (src_nonneg c hs)]
  exact src_le_lat c hs

/-- **G3.** At `b = 1` the exponential sums agree for every `s > 0`:
`P(s) (e^s - 1) = e^{sL} - 1`. -/
theorem expSum_eq (hb : c.b = 1) {s : ℝ} (hs : 0 < s) :
    c.expSum s * (Real.exp s - 1) = Real.exp (s * c.L) - 1 := by
  have hint : ∫ s in Ioi (0 : ℝ), (wL c.L s * pA s * (1 / (Real.exp s - 1))
      - wL c.L s * pA s * (c.expSum s / (Real.exp (s * c.L) - 1))) = 0 := by
    rw [integral_sub (integrableOn_lat c.L_pos) (integrableOn_src c),
      ← tsum_AK_eq_integral c.L_pos, ← Lsum_AK_eq_integral, Lsum_AK_eq c hb, sub_self]
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => by
      simp only [Pi.zero_apply, Pi.sub_apply]
      linarith [src_le_lat c hs]))
    ((integrableOn_lat c.L_pos).sub (integrableOn_src c))).mp hint
  have heq := Measure.eqOn_open_of_ae_eq hae isOpen_Ioi
    ((continuousOn_lat c.L).sub (continuousOn_src c)) continuousOn_const
  have h := heq hs
  simp only [Pi.zero_apply, Pi.sub_apply] at h
  have hpos : 0 < wL c.L s * pA s := mul_pos (Kernels.wL_bounds c.L_pos hs).1 (pA_pos hs)
  have h2 : 1 / (Real.exp s - 1) = c.expSum s / (Real.exp (s * c.L) - 1) := by
    have : wL c.L s * pA s * (1 / (Real.exp s - 1) - c.expSum s / (Real.exp (s * c.L) - 1)) = 0 := by
      linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hpos.ne'
    · linarith
  rw [div_eq_div_iff (exp_sub_one_pos hs).ne' (exp_sub_one_pos (mul_pos hs c.L_pos)).ne'] at h2
  linarith

end Chenciner.Eq
