/-
Blueprint §C, items C2–C5: elementary inequalities for the densities `p_A`, `p_B` and the
weight `w(s) = tanh (L s / 2)`.
-/
import Chenciner.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set

namespace Chenciner.Kernels

/-- `ring` after unfolding pointwise operations on functions (as produced by `HasDerivAt.add`
and friends). -/
macro "pi_ring" : tactic =>
  `(tactic| ((try simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply,
    Pi.pow_apply, Pi.div_apply, Pi.inv_apply]) <;> ring))

/-- A differentiable function with `f 0 ≥ 0` and `f' ≥ 0` on `(0, ∞)` is nonnegative on
`[0, ∞)`. -/
theorem nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0)
    (h' : ∀ x, 0 < x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hf y).continuousAt.continuousWithinAt)
      (fun y _ => (hf y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Ici] at hy
    rw [(hf y).deriv]; exact h' y hy
  exact h0.trans (hmono self_mem_Ici hx hx)

theorem hasDerivAt_exp_neg (s : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-s)) s := by
  have h := (hasDerivAt_id' s).neg.exp
  exact h.congr_deriv (by pi_ring)

theorem hasDerivAt_pA (s : ℝ) : HasDerivAt pA (s * Real.exp (-s)) s := by
  have h := (hasDerivAt_const s (1 : ℝ)).sub
    (((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s)).mul (hasDerivAt_exp_neg s))
  refine (h.congr_deriv ?_)
  pi_ring

theorem hasDerivAt_pB (s : ℝ) : HasDerivAt pB (1 - Real.exp (-s)) s := by
  have h := ((hasDerivAt_id' s).sub (hasDerivAt_const s (1 : ℝ))).add (hasDerivAt_exp_neg s)
  refine (h.congr_deriv ?_)
  pi_ring

theorem pA_zero : pA 0 = 0 := by simp [pA]
theorem pB_zero : pB 0 = 0 := by simp [pB]

theorem pA_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ pA s := by
  rcases hs.eq_or_lt with rfl | h
  · rw [pA_zero]
  · exact (pA_pos h).le

theorem pB_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ pB s := by
  rcases hs.eq_or_lt with rfl | h
  · rw [pB_zero]
  · exact (pB_pos h).le

/-- **C2.** `p_A ≤ p_B` (paper: `(p_B - p_A)' = p_A > 0`). -/
theorem pA_le_pB {s : ℝ} (hs : 0 ≤ s) : pA s ≤ pB s := by
  have key := nonneg_of_deriv_nonneg (f := fun s => pB s - pA s) (f' := fun s => pA s)
    (fun x => by
      refine ((hasDerivAt_pB x).sub (hasDerivAt_pA x)).congr_deriv ?_
      unfold pA; pi_ring)
    (by simp [pA_zero, pB_zero]) (fun x hx => (pA_pos hx).le) hs
  linarith

/-- `e^s + e^{-s} ≥ 2 + s²` for `s ≥ 0`. -/
theorem two_add_sq_le_exp_add {s : ℝ} (hs : 0 ≤ s) : 2 + s ^ 2 ≤ Real.exp s + Real.exp (-s) := by
  have h1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.exp x - Real.exp (-x) - 2 * x := by
    intro x hx
    refine nonneg_of_deriv_nonneg (f := fun x => Real.exp x - Real.exp (-x) - 2 * x)
      (f' := fun x => Real.exp x + Real.exp (-x) - 2) (fun y => ?_) (by simp) (fun y _ => ?_) hx
    · have h := ((Real.hasDerivAt_exp y).sub (hasDerivAt_exp_neg y)).sub
        ((hasDerivAt_id' y).const_mul (2 : ℝ))
      refine h.congr_deriv ?_
      pi_ring
    · have a := Real.add_one_le_exp y
      have b := Real.add_one_le_exp (-y)
      linarith
  have key := nonneg_of_deriv_nonneg (f := fun x => Real.exp x + Real.exp (-x) - 2 - x ^ 2)
    (f' := fun x => Real.exp x - Real.exp (-x) - 2 * x) (fun y => by
      have h := (((Real.hasDerivAt_exp y).add (hasDerivAt_exp_neg y)).sub
        (hasDerivAt_const y (2 : ℝ))).sub ((hasDerivAt_id' y).pow 2)
      refine h.congr_deriv ?_
      pi_ring) (by simp; norm_num) (fun y hy => h1 y hy.le) hs
  linarith

/-- **C3.** `p_A / p_B` is nonincreasing, in cross-multiplied form (paper (20)). -/
theorem pA_mul_pB_antitone {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s') :
    pA s' * pB s ≤ pA s * pB s' := by
  have hanti : AntitoneOn (fun x => pA x / pB x) (Ioi 0) := by
    have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => pA x / pB x)
        ((x * Real.exp (-x) * pB x - pA x * (1 - Real.exp (-x))) / pB x ^ 2) x :=
      fun x hx => (hasDerivAt_pA x).div (hasDerivAt_pB x) (pB_pos hx).ne'
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => by
        rw [interior_Ioi] at hy
        exact (hd y hy).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Ioi] at hy
    rw [(hd y hy).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hx : 0 < Real.exp (-y) := Real.exp_pos _
    have hxy : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    have h2 := two_add_sq_le_exp_add (le_of_lt (show (0 : ℝ) < y from hy))
    have e : y * Real.exp (-y) * pB y - pA y * (1 - Real.exp (-y))
        = -(Real.exp (-y) * (Real.exp y + Real.exp (-y) - 2 - y ^ 2)) := by
      unfold pA pB
      linear_combination hxy
    rw [e]
    have : 0 ≤ Real.exp (-y) * (Real.exp y + Real.exp (-y) - 2 - y ^ 2) :=
      mul_nonneg hx.le (by linarith)
    linarith
  have hs' : 0 < s' := lt_of_lt_of_le hs hss
  have h := hanti (show s ∈ Ioi (0 : ℝ) from hs) (show s' ∈ Ioi (0 : ℝ) from hs') hss
  simp only at h
  rwa [div_le_div_iff₀ (pB_pos hs') (pB_pos hs)] at h

/-- `sinh x ≤ x cosh x` for `x ≥ 0`. -/
theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  have key := nonneg_of_deriv_nonneg (f := fun x => x * Real.cosh x - Real.sinh x)
    (f' := fun x => x * Real.sinh x) (fun y => by
      have h := ((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
      refine h.congr_deriv ?_
      pi_ring) (by simp)
    (fun y hy => mul_nonneg hy.le (Real.sinh_pos_iff.mpr hy).le) hx
  linarith

theorem tanh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

theorem tanh_le_self {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos x)]
  exact sinh_le_mul_cosh hx

/-- **C4a.** -/
theorem wL_bounds {L s : ℝ} (hL : 0 < L) (hs : 0 < s) :
    0 < wL L s ∧ wL L s < 1 ∧ wL L s ≤ L * s / 2 := by
  have hx : 0 < L * s / 2 := by positivity
  exact ⟨tanh_pos hx, Real.tanh_lt_one _, tanh_le_self hx.le⟩

/-- `tanh x / x` is nonincreasing on `(0, ∞)`. -/
theorem tanh_div_antitone : AntitoneOn (fun x => Real.tanh x / x) (Ioi 0) := by
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => Real.sinh x / (x * Real.cosh x))
      ((Real.cosh x * (x * Real.cosh x) - Real.sinh x * (1 * Real.cosh x + x * Real.sinh x))
        / (x * Real.cosh x) ^ 2) x :=
    fun x hx => (Real.hasDerivAt_sinh x).div ((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x))
      (mul_pos hx (Real.cosh_pos x)).ne'
  have hanti : AntitoneOn (fun x => Real.sinh x / (x * Real.cosh x)) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => by
        rw [interior_Ioi] at hy
        exact (hd y hy).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Ioi] at hy
    have hy0 : (0 : ℝ) < y := hy
    rw [(hd y hy).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have h1 := Real.cosh_sq_sub_sinh_sq y
    have h2 : y ≤ Real.sinh y := Real.self_le_sinh_iff.mpr hy0.le
    have h3 := Real.one_le_cosh y
    have h4 : y * 1 ≤ Real.sinh y * Real.cosh y :=
      mul_le_mul h2 h3 zero_le_one (hy0.le.trans h2)
    nlinarith
  intro x hx y hy hxy
  have := hanti hx hy hxy
  simp only at this ⊢
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, div_div, div_div,
    mul_comm (Real.cosh y), mul_comm (Real.cosh x)]
  exact this

/-- **C4b.** `v(s) = w(s)/s` is nonincreasing (paper, Section 5). -/
theorem wL_div_antitone {L s s' : ℝ} (hL : 0 < L) (hs : 0 < s) (hss : s ≤ s') :
    wL L s' / s' ≤ wL L s / s := by
  have hs' : 0 < s' := lt_of_lt_of_le hs hss
  have h := tanh_div_antitone (by positivity : (0 : ℝ) < L * s / 2)
    (by positivity : (0 : ℝ) < L * s' / 2)
    (by have := mul_le_mul_of_nonneg_left hss hL.le; linarith)
  simp only at h
  have e : ∀ u : ℝ, 0 < u → wL L u / u = L / 2 * (Real.tanh (L * u / 2) / (L * u / 2)) := by
    intro u hu
    unfold wL
    field_simp
  rw [e s hs, e s' hs']
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **C5.** Growth bounds for the densities. -/
theorem pA_pB_bounds {s : ℝ} (hs : 0 ≤ s) :
    pA s ≤ s ^ 2 / 2 ∧ pA s ≤ 1 ∧ pB s ≤ s ^ 2 / 2 ∧ pB s ≤ s := by
  have he : 0 < Real.exp (-s) := Real.exp_pos _
  have he1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have key := nonneg_of_deriv_nonneg (f := fun x => x ^ 2 / 2 - pA x)
      (f' := fun x => x - x * Real.exp (-x)) (fun y => by
        have h := (((hasDerivAt_id' y).pow 2).div_const 2).sub (hasDerivAt_pA y)
        refine h.congr_deriv ?_
        pi_ring) (by simp [pA_zero]) (fun y hy => by
          have : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          nlinarith) hs
    linarith
  · unfold pA
    nlinarith
  · have key := nonneg_of_deriv_nonneg (f := fun x => x ^ 2 / 2 - pB x)
      (f' := fun x => pB x) (fun y => by
        have h := (((hasDerivAt_id' y).pow 2).div_const 2).sub (hasDerivAt_pB y)
        refine h.congr_deriv ?_
        unfold pB; pi_ring) (by simp [pB_zero]) (fun y hy => (pB_pos hy).le) hs
    linarith
  · unfold pB
    linarith

end Chenciner.Kernels
