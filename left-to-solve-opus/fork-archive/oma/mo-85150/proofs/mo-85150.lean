import OMAStatements.S_mo_85150

namespace MO85150Aux
open Real

theorem exp_pow_le (j : ℕ) (hj : 1 ≤ j) (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-x) * x ^ j ≤ Real.exp (-(j : ℝ)) * (j : ℝ) ^ j := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  rcases hx.eq_or_lt with h0 | hpos
  · subst h0
    rw [zero_pow (by omega), mul_zero]
    positivity
  · set t := x / j with ht
    have hxt : x = j * t := by rw [ht]; field_simp
    have htpos : 0 ≤ t := by positivity
    have h1 : t ≤ Real.exp (t - 1) := by
      have := Real.add_one_le_exp (t - 1); linarith
    have h2 : t ^ j ≤ Real.exp (t - 1) ^ j := pow_le_pow_left₀ htpos h1 j
    have h3 : Real.exp (t - 1) ^ j = Real.exp (x - j) := by
      rw [← Real.exp_nat_mul, hxt]; congr 1; ring
    calc Real.exp (-x) * x ^ j = (j : ℝ) ^ j * (Real.exp (-x) * t ^ j) := by
          rw [hxt, mul_pow]; ring
      _ ≤ (j : ℝ) ^ j * (Real.exp (-x) * Real.exp (x - j)) := by
          gcongr
          rw [← h3]; exact h2
      _ = Real.exp (-(j : ℝ)) * (j : ℝ) ^ j := by
          rw [← Real.exp_add]; ring_nf

theorem key (j : ℕ) (hj : 1 ≤ j) (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-x) * x ^ j / (j.factorial : ℝ) ≤ 1 / Real.sqrt (2 * j) / Real.sqrt Real.pi := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hs := Stirling.sqrt_pi_le_stirlingSeq (n := j) (by omega)
  unfold Stirling.stirlingSeq at hs
  have hfac : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hsq : 0 < Real.sqrt (2 * j) := Real.sqrt_pos.mpr (by positivity)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpow : 0 < ((j : ℝ) / Real.exp 1) ^ j := by positivity
  have heq : Real.exp (-(j : ℝ)) * (j : ℝ) ^ j = ((j : ℝ) / Real.exp 1) ^ j := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg]; field_simp
  have hb : ((j : ℝ) / Real.exp 1) ^ j / (j.factorial : ℝ) ≤ 1 / Real.sqrt (2 * j) / Real.sqrt Real.pi := by
    rw [le_div_iff₀ hpi, div_mul_eq_mul_div, div_le_iff₀ hfac]
    rw [le_div_iff₀ (by positivity)] at hs
    calc ((j : ℝ) / Real.exp 1) ^ j * Real.sqrt Real.pi
        ≤ ((j : ℝ) / Real.exp 1) ^ j * ((j.factorial : ℝ) / (Real.sqrt (2 * j) * ((j : ℝ) / Real.exp 1) ^ j)) := by
          gcongr
          rw [le_div_iff₀ (by positivity)]; exact hs
      _ = 1 / Real.sqrt (2 * j) * (j.factorial : ℝ) := by field_simp
  calc Real.exp (-x) * x ^ j / (j.factorial : ℝ)
      ≤ Real.exp (-(j : ℝ)) * (j : ℝ) ^ j / (j.factorial : ℝ) := by
        exact div_le_div_of_nonneg_right (exp_pow_le j hj x hx) hfac.le
    _ = ((j : ℝ) / Real.exp 1) ^ j / (j.factorial : ℝ) := by rw [heq]
    _ ≤ _ := hb

theorem sqrt_two_pow (k : ℕ) : Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := by
  rw [show (2 : ℝ) ^ k = ((Real.sqrt 2) ^ k) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]]
  exact Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)

theorem bound_le (k : ℕ) :
    1 / Real.sqrt (2 * ((2 ^ k : ℕ) : ℝ)) / Real.sqrt Real.pi ≤ (1 / Real.sqrt 2) ^ k := by
  have hpi : 1 ≤ Real.sqrt Real.pi := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have h2k : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ k) := Real.sqrt_pos.mpr (by positivity)
  push_cast
  calc 1 / Real.sqrt (2 * 2 ^ k) / Real.sqrt Real.pi ≤ 1 / Real.sqrt (2 * 2 ^ k) :=
        div_le_self (by positivity) hpi
    _ ≤ 1 / Real.sqrt ((2 : ℝ) ^ k) := by
        gcongr
        linarith [pow_pos (show (0:ℝ) < 2 by norm_num) k]
    _ = (1 / Real.sqrt 2) ^ k := by rw [sqrt_two_pow, one_div_pow]

end MO85150Aux

open MO85150Aux in
theorem OMA.solution : type_of% @OMA.S_mo_85150.main := by
  set l := Filter.comap (fun z : ℂ => ‖z‖) Filter.atTop
  have hfun : (fun z : ℂ => Real.exp (-‖z‖ ^ 2) *
        ∑' k : ℕ, ‖z‖ ^ (2 ^ (k + 1)) / ((2 ^ k).factorial : ℝ)) =
      fun z : ℂ => ∑' k : ℕ, Real.exp (-(‖z‖ ^ 2)) * (‖z‖ ^ 2) ^ (2 ^ k) / ((2 ^ k).factorial : ℝ) := by
    funext z
    rw [← tsum_mul_left]
    congr 1; funext k
    rw [← pow_mul, ← pow_succ']; ring
  rw [hfun]
  have hnorm : Filter.Tendsto (fun z : ℂ => ‖z‖ ^ 2) l Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num)).comp Filter.tendsto_comap
  have := tendsto_tsum_of_dominated_convergence (𝓕 := l)
    (f := fun z k => Real.exp (-(‖z‖ ^ 2)) * (‖z‖ ^ 2) ^ (2 ^ k) / ((2 ^ k).factorial : ℝ))
    (g := fun _ => (0 : ℝ)) (bound := fun k => (1 / Real.sqrt 2) ^ k)
    (summable_geometric_of_lt_one (by positivity) (by
      rw [div_lt_one (by positivity)]
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)))
    (fun k => by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 ^ k)).comp hnorm
      have h2 := h.div_const ((2 ^ k).factorial : ℝ)
      simp only [zero_div] at h2
      refine h2.congr (fun z => ?_)
      simp only [Function.comp]; ring)
    (Filter.Eventually.of_forall (fun z k => by
      have hx : 0 ≤ ‖z‖ ^ 2 := by positivity
      rw [Real.norm_of_nonneg (by positivity)]
      exact (key (2 ^ k) Nat.one_le_two_pow _ hx).trans (bound_le k)))
  simpa using this
