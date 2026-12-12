import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Scalar certificates for joins in the weighted mixed-cell problem

The input bounds on triangulations and mixed-cell counts are hypotheses.
This module does not count projected simplices or construct a lift.
The variables T and U denote the two pure counts and W is the sum of
the mixed counts with their binomial weights.
-/

open Filter

namespace PlanarTriangulation.MixedSubdivision.JoinObstructions

/-- Keep the two pure terms and the degree-one term in the second variable. -/
theorem firstMixedTerm {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {d : ℕ} (hd : 2 ≤ d) :
    x ^ d + y ^ d + d * x ^ (d - 1) * y ≤ (x + y) ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num; nlinarith
  | succ n hn ih =>
    have hsucc : x ^ (n - 1) * x = x ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hm := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    rw [Nat.add_sub_cancel, pow_succ, pow_succ, pow_succ]
    push_cast
    calc
      _ = (x ^ n + y ^ n + n * x ^ (n - 1) * y) * (x + y)
          - x * y ^ n - n * x ^ (n - 1) * y ^ 2 := by
        linear_combination - (n : ℝ) * y * hsucc
      _ ≤ _ := by
        exact le_trans (sub_le_self _ (by positivity))
          (le_trans (sub_le_self _ (by positivity)) hm)

/-- If the mixed contribution falls short of the leading power of T,
the target fails for any second summand with at least one simplex. -/
theorem failureFromLeadingPower {T U W : ℝ} {d : ℕ} (hd : 2 ≤ d)
    (hT : 0 ≤ T) (hU : 1 ≤ U) (hW : W < T ^ (((d : ℝ) - 1) / d)) :
    T + U + W < (T ^ (1 / (d : ℝ)) + U ^ (1 / (d : ℝ))) ^ d := by
  have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hd₀ : 0 < (d : ℝ) := by linarith
  have hy : 1 ≤ U ^ (1 / (d : ℝ)) := Real.one_le_rpow hU (by positivity)
  have hU₀ : 0 ≤ U := by linarith
  have hm := firstMixedTerm
    (Real.rpow_nonneg hT (1 / d)) (le_trans zero_le_one hy) hd
  rw [← Real.rpow_mul_natCast hT, ← Real.rpow_mul_natCast hU₀,
    one_div_mul_cancel hd₀.ne', Real.rpow_one, Real.rpow_one,
    ← Real.rpow_mul_natCast hT, Nat.cast_sub (show 1 ≤ d by omega),
    Nat.cast_one, one_div_mul_eq_div] at hm
  apply lt_of_lt_of_le _ hm
  refine add_lt_add_right (lt_of_lt_of_le hW ?_) _
  have ht := Real.rpow_nonneg hT (((d : ℝ) - 1) / d)
  exact le_trans (le_mul_of_one_le_left ht hd₁)
    (le_mul_of_one_le_right (by positivity) hy)

/-- The obstruction at a single scale, with arbitrary real exponents. -/
theorem obstructionAtScale {d : ℕ} {a b c C L T U W : ℝ}
    (hd : 2 ≤ d) (hc : 0 < c) (hL : 0 < L)
    (hT : c * L ^ a ≤ T) (hU : 1 ≤ U) (hW : W ≤ C * L ^ b)
    (hlarge : C < c ^ (((d : ℝ) - 1) / d) *
      L ^ (a * (((d : ℝ) - 1) / d) - b)) :
    T + U + W < (T ^ (1 / (d : ℝ)) + U ^ (1 / (d : ℝ))) ^ d := by
  have ht : 0 ≤ c * L ^ a := by positivity
  have hr : 0 ≤ ((d : ℝ) - 1) / d := by
    have h : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    exact div_nonneg (sub_nonneg.mpr h) (by positivity)
  apply failureFromLeadingPower hd (ht.trans hT) hU
  refine lt_of_lt_of_le (lt_of_le_of_lt hW
    (mul_lt_mul_of_pos_right hlarge (Real.rpow_pos_of_pos hL b))) ?_
  rw [mul_assoc, ← Real.rpow_add hL, sub_add_cancel, Real.rpow_mul hL.le,
    ← Real.mul_rpow hc.le (Real.rpow_nonneg hL.le a)]
  exact Real.rpow_le_rpow ht hT hr

/-- Simultaneous eventual failure for every choice of counts meeting the
specified bounds. The quantifier over counts is inside that over scales. -/
def EventuallyFails (d : ℕ) (a b c C : ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ T U W : ℝ, c * L ^ a ≤ T → 1 ≤ U →
    W ≤ C * L ^ b →
    T + U + W < (T ^ (1 / (d : ℝ)) + U ^ (1 / (d : ℝ))) ^ d

theorem failureFromExponentGap {d : ℕ} {a b c C : ℝ}
    (hd : 2 ≤ d) (hc : 0 < c)
    (hgap : b < a * (((d : ℝ) - 1) / d)) :
    EventuallyFails d a b c C := by
  let q := ((d : ℝ) - 1) / d
  have hscale := (tendsto_rpow_atTop (sub_pos.mpr hgap)).eventually
    (eventually_gt_atTop (C / c ^ q))
  unfold EventuallyFails
  filter_upwards [eventually_gt_atTop (0 : ℝ), hscale] with L hL hscaleL
  intro T U W hT hU hW
  exact obstructionAtScale hd hc hL hT hU hW
    ((div_lt_iff₀' (Real.rpow_pos_of_pos hc q)).mp hscaleL)

/-- For a join of r segments the gap in dimension 2r-1 is (r-1)/(2r-1). -/
theorem oddJoinFailure {r : ℕ} (hr : 2 ≤ r) (C : ℝ) :
    EventuallyFails (2*r-1) r ((r : ℝ)-1) 1 C := by
  apply failureFromExponentGap (by omega) zero_lt_one
  have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  rw [Nat.cast_sub (show 1 ≤ 2*r by omega)]
  push_cast
  rw [← mul_div_assoc, lt_div_iff₀ (by linarith : 0 < 2 * (r : ℝ) - 1)]
  nlinarith

/-- The precise even-dimensional exponent identity includes s=1, where
the gain vanishes. -/
theorem evenExponentIdentity (s : ℕ) :
    ((s : ℝ)+3) * (((↑(2*s+2 : ℕ) : ℝ) - 1) / (↑(2*s+2 : ℕ) : ℝ)) =
      (s : ℝ) + 2 + (s - 1) / (2*s+2) := by
  push_cast
  have hp : 0 < 2*(s : ℝ) + 2 := by positivity
  field_simp
  ring

/-- Even joins with a real partner. An arbitrarily small positive loss in
the ray exponent is allowed, provided it is below the displayed gap. -/
theorem realPartnerJoinFailure {s : ℕ} (hs : 2 ≤ s) {ε c : ℝ} (C : ℝ)
    (hc : 0 < c) (hε : ε < ((s : ℝ)-1)/(2*s+2)) :
    EventuallyFails (2*s+2) ((s : ℝ)+3) ((s : ℝ)+2+ε) c C := by
  apply failureFromExponentGap (by omega) hc
  rw [evenExponentIdentity]
  linarith

/-- Rational construction at an explicit finite scale. -/
theorem rationalPartnerFiniteFailure {s : ℕ} (hs : 2 ≤ s) {C L T U W : ℝ}
    (hC : 0 ≤ C) (hL : 0 < L) (hT : L ^ (s+3) / 8 ≤ T) (hU : 1 ≤ U)
    (hW : W ≤ C * L ^ (s+2)) (hlarge : (8*C) ^ (2*s+2) < L ^ (s-1)) :
    T + U + W < (T ^ (1 / (↑(2*s+2 : ℕ) : ℝ)) +
      U ^ (1 / (↑(2*s+2 : ℕ) : ℝ))) ^ (2*s+2) := by
  let d := 2*s+2
  have hd : 2 ≤ d := by unfold d; omega
  have hd₀ : 0 < (d : ℝ) := by positivity
  have hsmall : (8*C) < L ^ (((s : ℝ)-1)/(2*s+2)) := by
    have h := Real.rpow_lt_rpow (by positivity) hlarge
      (by positivity : 0 < 1 / (d : ℝ))
    rw [← Real.rpow_natCast_mul (show 0 ≤ 8*C by positivity),
      show (↑(2*s+2 : ℕ) : ℝ) = (d : ℝ) from rfl,
      mul_one_div_cancel hd₀.ne', Real.rpow_one,
      ← Real.rpow_natCast_mul hL.le, Nat.cast_sub (show 1 ≤ s by omega),
      Nat.cast_one, mul_one_div] at h
    unfold d at h
    push_cast at h
    exact h
  have hpow : (1/8 : ℝ) ≤ (1/8 : ℝ) ^ (((d : ℝ)-1)/d) := by
    have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/8)
      (by norm_num) (show ((d : ℝ)-1)/d ≤ 1 by
        rw [div_le_iff₀ hd₀]; linarith)
    rwa [Real.rpow_one] at h
  have ht : (1/8 : ℝ) * L ^ ((s : ℝ)+3) ≤ T := by
    rw [show (s : ℝ)+3 = (↑(s+3 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    linarith
  have hw : W ≤ C * L ^ ((s : ℝ)+2) := by
    rw [show (s : ℝ)+2 = (↑(s+2 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    exact hW
  apply obstructionAtScale hd (by norm_num) hL ht hU hw
  unfold d
  rw [evenExponentIdentity, add_sub_cancel_left]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hpow (by positivity))
  linarith

/-- Sum a finite collection of slope classes. For width D the neighboring
rays give q D² ≤ 2(KL)², and the class contributes at most q(2D)³.
The dyadic widths have sum at most 2L. -/
theorem dyadicThirdMoment {ι : Type*} (classes : Finset ι) (D q M : ι → ℝ)
    {L K : ℝ} (hD : ∀ i ∈ classes, 0 ≤ D i)
    (hwidths : ∑ i ∈ classes, D i ≤ 2*L)
    (hslopes : ∀ i ∈ classes, q i * D i ^ 2 ≤ 2 * (K * L) ^ 2)
    (hclass : ∀ i ∈ classes, M i ≤ q i * (2*D i) ^ 3) :
    ∑ i ∈ classes, M i ≤ 32*K^2*L^3 := by
  calc
    _ ≤ ∑ i ∈ classes, (16 * (K * L)^2) * D i := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hm := mul_le_mul_of_nonneg_right (hslopes i hi) (hD i hi)
      linarith only [hclass i hi, hm]
    _ = 16 * (K * L)^2 * ∑ i ∈ classes, D i := by rw [Finset.mul_sum]
    _ ≤ 16 * (K * L)^2 * (2*L) := mul_le_mul_of_nonneg_left hwidths (by positivity)
    _ = _ := by ring

/-- Apply finite Cauchy–Schwarz to the projective fibers. Here hmoment
is the third-moment bound from the neighboring-slope argument. -/
theorem projectiveFiberCount {ι : Type*} (images : Finset ι) (f : ι → ℝ)
    {L K : ℝ} (hL : 0 < L) (hK : 0 < K)
    (htotal : ∑ i ∈ images, f i = L ^ 3)
    (hmoment : ∑ i ∈ images, f i ^ 2 ≤ 32 * K ^ 2 * L ^ 3) :
    L ^ 3 / (32 * K ^ 2) ≤ images.card := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq images (fun _ => (1:ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, htotal] at h
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < L ^ 3)
  calc
    _ = (L ^ 3) ^ 2 := by ring
    _ ≤ _ := h
    _ ≤ (images.card : ℝ) * (32 * K ^ 2 * L ^ 3) :=
      mul_le_mul_of_nonneg_left hmoment (by positivity)
    _ = _ := by ring

/-- The coefficient-box exponent is at most 2+ε when k' ≤ (1+ε/2)k. -/
theorem coefficientBoxExponent {k k' ε : ℝ}
    (hk : 0 < k) (hg : k' ≤ (1+ε/2)*k) : 2*k'/k ≤ 2+ε := by
  rw [div_le_iff₀ hk]
  linarith

/-- Arithmetic for the single lift of a planar–segment join with a generic
simplex in dimension four. Here u is the nonnegative fourth root of τs. -/
theorem genericFourDimJoin {N τ s u m₁ m₂ m₃ : ℝ}
    (hN : τ + 5 ≤ 2*N) (hs : 1 ≤ s) (hu : 1 ≤ u) (hT : u ^ 4 = τ*s)
    (h₃ : (N-1)*s + τ ≤ m₃) (h₂ : τ ≤ m₂) (h₁ : 1 ≤ m₁) :
    (u+1)^4 < τ*s + 4*m₃ + 6*m₂ + 4*m₁ + 1 := by
  have ht : 0 < τ := pos_of_mul_pos_left (hT ▸ (by positivity : 0 < u^4)) (by linarith)
  have hcoef : 2*τ*s + 6*s ≤ 4*(N-1)*s := by
    nlinarith [mul_le_mul_of_nonneg_right hN (show 0 ≤ s by linarith)]
  have ham : 14*u^2 ≤ 6*s+10*τ := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [sq_nonneg (6*s-10*τ), hT, mul_pos ht (show 0 < s by linarith)]
  have hpos : 0 < 6*u^2-4*u+4 := by nlinarith [sq_nonneg (u-1)]
  linarith only [h₁, h₂, h₃, hT, hcoef, ham, hpos, sq_nonneg (u*(u-1))]

#print axioms firstMixedTerm
#print axioms failureFromLeadingPower
#print axioms obstructionAtScale
#print axioms failureFromExponentGap
#print axioms oddJoinFailure
#print axioms evenExponentIdentity
#print axioms realPartnerJoinFailure
#print axioms rationalPartnerFiniteFailure
#print axioms dyadicThirdMoment
#print axioms projectiveFiberCount
#print axioms coefficientBoxExponent
#print axioms genericFourDimJoin

end PlanarTriangulation.MixedSubdivision.JoinObstructions
