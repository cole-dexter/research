/-
Blueprint D2 (paper eq. (14), integral form):
`∫_0^∞ (e^{-st} + e^{-s(L-t)}) / (1 + e^{-Ls}) ds = (π/L) csc (π t / L)`.
The alternating geometric expansion of `1 / (1 + e^{-Ls})` is done inside the integral with
dominated convergence (partial sums bounded by `2`), and the resulting conditionally convergent
series is identified with the cosecant series D1.
-/
import Chenciner.Period.Basic
import Chenciner.Period.Csc

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace Chenciner.Period

/-- `∫_0^∞ e^{-sa} ds = 1/a`. -/
theorem integral_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-(s * a)) = 1 / a := by
  have h := integral_exp_mul_Ioi (a := -a) (by linarith) 0
  have e : (fun s : ℝ => Real.exp (-(s * a))) = fun s => Real.exp (-a * s) := by
    funext s; congr 1; ring
  rw [e, h]
  have ha' : a ≠ 0 := ha.ne'
  simp

theorem integrableOn_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => Real.exp (-(s * a))) (Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0
  have e : (fun s : ℝ => Real.exp (-(s * a))) = fun s => Real.exp (-a * s) := by
    funext s; congr 1; ring
  rw [e]; exact h

/-- The partial sums of the alternating expansion, integrated term by term. -/
theorem integral_partial {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (htL : t < L) (N : ℕ) :
    ∫ s in Ioi (0 : ℝ), (Real.exp (-(s * t)) + Real.exp (-(s * (L - t))))
        * ((1 - (-Real.exp (-(L * s))) ^ N) / (1 + Real.exp (-(L * s))))
      = ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (1 / (t + n * L) + 1 / ((n + 1) * L - t)) := by
  have hpt : ∀ s : ℝ, (Real.exp (-(s * t)) + Real.exp (-(s * (L - t))))
        * ((1 - (-Real.exp (-(L * s))) ^ N) / (1 + Real.exp (-(L * s))))
      = ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n *
          (Real.exp (-(s * (t + n * L))) + Real.exp (-(s * ((n + 1) * L - t)))) := by
    intro s
    have hq := Real.exp_pos (-(L * s))
    have hne : -Real.exp (-(L * s)) ≠ 1 := by linarith
    have hg := geom_sum_eq hne N
    have hterm : ∀ n : ℕ, (-1 : ℝ) ^ n *
          (Real.exp (-(s * (t + n * L))) + Real.exp (-(s * ((n + 1) * L - t))))
        = (Real.exp (-(s * t)) + Real.exp (-(s * (L - t)))) * (-Real.exp (-(L * s))) ^ n := by
      intro n
      have e1 : Real.exp (-(s * (t + n * L))) = Real.exp (-(s * t)) * Real.exp (-(L * s)) ^ n := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (-(s * ((n + 1) * L - t)))
          = Real.exp (-(s * (L - t))) * Real.exp (-(L * s)) ^ n := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      rw [e1, e2, neg_pow]; ring
    rw [Finset.sum_congr rfl (fun n _ => hterm n), ← Finset.mul_sum, hg]
    congr 1
    have h1 : -Real.exp (-(L * s)) - 1 ≠ 0 := by linarith
    have h2 : 1 + Real.exp (-(L * s)) ≠ 0 := by linarith
    field_simp
    ring
  simp_rw [hpt]
  have hint : ∀ n : ℕ, IntegrableOn (fun s : ℝ => (-1 : ℝ) ^ n *
      (Real.exp (-(s * (t + n * L))) + Real.exp (-(s * ((n + 1) * L - t))))) (Ioi 0) := by
    intro n
    have h1 : 0 < t + n * L := by positivity
    have h2 : 0 < (n + 1) * L - t := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hL.le]
    exact ((integrableOn_exp_neg_mul h1).add (integrableOn_exp_neg_mul h2)).const_mul _
  rw [integral_finsetSum _ (fun n _ => hint n)]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have h1 : 0 < t + n * L := by positivity
  have h2 : 0 < (n + 1) * L - t := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hL.le]
  rw [integral_const_mul, integral_add (integrableOn_exp_neg_mul h1) (integrableOn_exp_neg_mul h2),
    integral_exp_neg_mul h1, integral_exp_neg_mul h2]

/-- Algebraic comparison of the integrated partial sums with the partial sums of D1. -/
theorem partial_eq {L x : ℝ} (hL : 0 < L) (hx : 0 < x) (hx1 : x < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (1 / (x * L + n * L) + 1 / ((n + 1) * L - x * L))
      = 1 / L * (1 / x + ∑ n ∈ Finset.range N,
          (-1 : ℝ) ^ (n + 1) * (1 / (x - ((n : ℝ) + 1)) + 1 / (x + ((n : ℝ) + 1)))
          - (-1) ^ N / (x + N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : x + (N : ℝ) ≠ 0 := by linarith
    have h2 : x + ((N : ℝ) + 1) ≠ 0 := by linarith
    have h3 : x - ((N : ℝ) + 1) ≠ 0 := by linarith
    have h4 : ((N : ℝ) + 1) * L - x * L ≠ 0 := by nlinarith
    have h5 : x * L + N * L ≠ 0 := by nlinarith
    have h6 : ((N : ℝ) + 1) - x ≠ 0 := by linarith
    have hL' : L ≠ 0 := hL.ne'
    have e4 : ((N : ℝ) + 1) * L - x * L = (((N : ℝ) + 1) - x) * L := by ring
    have e5 : x * L + N * L = (x + N) * L := by ring
    push_cast
    rw [e4, e5]
    field_simp
    ring

/-- **D2.** Eq. (14), integral form. -/
theorem integral_csc {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (htL : t < L) :
    ∫ s in Ioi (0 : ℝ), (Real.exp (-(s * t)) + Real.exp (-(s * (L - t)))) / (1 + Real.exp (-(L * s)))
      = hper L t := by
  have hLt : 0 < L - t := by linarith
  set x : ℝ := t / L with hxdef
  have hx : 0 < x := div_pos ht hL
  have hx1 : x < 1 := (div_lt_one hL).2 htL
  have htx : t = x * L := by rw [hxdef]; field_simp
  -- dominated convergence
  have hdc : Tendsto (fun N : ℕ => ∫ s in Ioi (0 : ℝ),
        (Real.exp (-(s * t)) + Real.exp (-(s * (L - t))))
          * ((1 - (-Real.exp (-(L * s))) ^ N) / (1 + Real.exp (-(L * s))))) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ),
        (Real.exp (-(s * t)) + Real.exp (-(s * (L - t)))) / (1 + Real.exp (-(L * s))))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun s => 2 * (Real.exp (-(s * t)) + Real.exp (-(s * (L - t))))) ?_ ?_ ?_ ?_
    · intro N
      refine Continuous.aestronglyMeasurable ?_
      refine Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) ?_)
      intro s; have := Real.exp_pos (-(L * s)); linarith
    · exact ((integrableOn_exp_neg_mul ht).add (integrableOn_exp_neg_mul hLt)).const_mul 2
    · intro N
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
      have hq := Real.exp_pos (-(L * s))
      have hq1 := exp_neg_lt_one hL hs
      have hE : 0 < Real.exp (-(s * t)) + Real.exp (-(s * (L - t))) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hE, mul_comm 2]
      refine mul_le_mul_of_nonneg_left ?_ hE.le
      rw [abs_div, abs_of_pos (show 0 < 1 + Real.exp (-(L * s)) by linarith),
        div_le_iff₀ (by linarith)]
      have hp : |(-Real.exp (-(L * s))) ^ N| ≤ 1 := by
        rw [abs_pow, abs_neg, abs_of_pos hq]
        exact pow_le_one₀ hq.le hq1.le
      have := abs_sub (1 : ℝ) ((-Real.exp (-(L * s))) ^ N)
      rw [abs_one] at this
      nlinarith
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
      have hq := Real.exp_pos (-(L * s))
      have hq1 := exp_neg_lt_one hL hs
      have hp : Tendsto (fun N : ℕ => (-Real.exp (-(L * s))) ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_neg, abs_of_pos hq]; exact hq1)
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).div_const (1 + Real.exp (-(L * s)))
      have := this.const_mul (Real.exp (-(s * t)) + Real.exp (-(s * (L - t))))
      have e : (Real.exp (-(s * t)) + Real.exp (-(s * (L - t)))) / (1 + Real.exp (-(L * s)))
          = (Real.exp (-(s * t)) + Real.exp (-(s * (L - t))))
            * ((1 - 0) / (1 + Real.exp (-(L * s)))) := by ring
      rw [e]; exact this
  -- the series side
  have hint : ∀ n : ℤ, x ≠ n := by
    intro n h
    have h0 : (0 : ℝ) < n := h ▸ hx
    have h1 : (n : ℝ) < 1 := h ▸ hx1
    have h0' : 0 < n := by exact_mod_cast h0
    have h1' : n < 1 := by exact_mod_cast h1
    omega
  have hser := (hasSum_csc hint).tendsto_sum_nat
  have hzero : Tendsto (fun N : ℕ => (-1 : ℝ) ^ N / (x + N)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ => 1 / (x + (N : ℝ))) ?_ ?_
    · intro N
      have : 0 < x + (N : ℝ) := by positivity
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_of_nonneg this.le]
    · exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop)
  have hlim := (((tendsto_const_nhds (x := 1 / x)).add hser).sub hzero).const_mul (1 / L)
  have hfun : (fun N : ℕ => ∫ s in Ioi (0 : ℝ),
        (Real.exp (-(s * t)) + Real.exp (-(s * (L - t))))
          * ((1 - (-Real.exp (-(L * s))) ^ N) / (1 + Real.exp (-(L * s)))))
      = fun N : ℕ => 1 / L * (1 / x + ∑ n ∈ Finset.range N,
          (-1 : ℝ) ^ (n + 1) * (1 / (x - ((n : ℝ) + 1)) + 1 / (x + ((n : ℝ) + 1)))
          - (-1) ^ N / (x + N)) := by
    funext N
    rw [integral_partial hL ht htL N, ← partial_eq hL hx hx1 N, htx]
  rw [hfun] at hdc
  have := tendsto_nhds_unique hdc hlim
  rw [this]
  unfold hper
  have e : Real.pi * t / L = Real.pi * x := by rw [hxdef]; ring
  rw [e]
  ring

end Chenciner.Period
