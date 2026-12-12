import Mathlib.Tactic

namespace PlanarTriangulation.MixedSubdivision.HollowTerminalInterpolation

/-!
# Scalar certificates for the hollow-polygon terminal comparison

Section 5 of the manuscript supplies the row bounds from the geometric
construction. This module checks deductions from those bounds, including
the use of the excess `D` and the penalty `γ` when the shortfall is positive.
The higher-dimensional examples at the end check arithmetic conditioned on
bounds for the numbers of mixed cells.
-/

/-- Direct cross-term sufficiency: `X² ≥ s t₀`, `W² ≥ s t₁`, and `X W ≥ s (2i - 2)` imply
the single-layer interpolation inequality for all `u, f ≥ 0`. -/
theorem interpFromCross {u f X W s t₀ t₁ k : ℝ}
    (hu : 0 ≤ u) (hf : 0 ≤ f)
    (hX : s * t₀ ≤ X ^ 2) (hW : s * t₁ ≤ W ^ 2) (hXW : s * k ≤ X * W) :
    s * (u ^ 2 * t₀ + 2 * u * f * k + f ^ 2 * t₁) ≤ (u * X + f * W) ^ 2 := by
  have t1 : 0 ≤ u ^ 2 * (X ^ 2 - s * t₀) := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hX)
  have t2 : 0 ≤ 2 * (u * f) * (X * W - s * k) :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hu hf)) (sub_nonneg.mpr hXW)
  have t3 : 0 ≤ f ^ 2 * (W ^ 2 - s * t₁) := mul_nonneg (sq_nonneg f) (sub_nonneg.mpr hW)
  nlinarith

/-- Discriminant / AM–GM margin sufficiency: when `X W < s (2i - 2)`, the inequality
`(X² - s t₀)(W² - s t₁) ≥ (s (2i - 2) - X W)²` together with `X² ≥ s t₀` and `W² ≥ s t₁`
implies `(u X + f W)² ≥ s (u² t₀ + 2 u f (2i - 2) + f² t₁)` for all `u, f ≥ 0`. -/
theorem interpFromMargin {u f X W s t₀ t₁ k : ℝ}
    (hu : 0 ≤ u) (hf : 0 ≤ f)
    (hX : s * t₀ ≤ X ^ 2) (hW : s * t₁ ≤ W ^ 2)
    (hmargin : (s * k - X * W) ^ 2 ≤ (X ^ 2 - s * t₀) * (W ^ 2 - s * t₁)) :
    s * (u ^ 2 * t₀ + 2 * u * f * k + f ^ 2 * t₁) ≤ (u * X + f * W) ^ 2 := by
  rcases le_or_gt (s * k) (X * W) with hcross | hcross
  · exact interpFromCross hu hf hX hW hcross
  · set A := X ^ 2 - s * t₀
    set B := W ^ 2 - s * t₁
    set sig := s * k - X * W
    have hA : 0 ≤ A := sub_nonneg.mpr hX
    have hsig : 0 < sig := sub_pos.mpr hcross
    have hA_pos : 0 < A := by
      by_contra hA_le
      have hA0 : A = 0 := le_antisymm (not_lt.mp hA_le) hA
      rw [hA0, zero_mul] at hmargin
      nlinarith [sq_pos_of_pos hsig]
    have hquad : 0 ≤ (A * u - sig * f) ^ 2 + (A * B - sig ^ 2) * f ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hmargin) (sq_nonneg f))
    have hexpand : A * ((u * X + f * W) ^ 2 - s * (u ^ 2 * t₀ + 2 * u * f * k + f ^ 2 * t₁))
        = (A * u - sig * f) ^ 2 + (A * B - sig ^ 2) * f ^ 2 := by
      dsimp [A, B, sig]
      ring
    rw [← hexpand] at hquad
    exact nonneg_of_mul_nonneg_right hquad hA_pos |> sub_nonneg.mp

/-- Section 5, Step 2 (`u_r = 0, u₀ ≥ 2, r ≥ 2`): `W (W + s + 2) ≥ s (2i - 2)`. -/
theorem step2_ur_zero_cross {W s r σ q η k : ℝ}
    (hs : 0 ≤ s) (hr2 : 2 ≤ r) (hrσ : σ ≤ r) (hσs : σ ≤ s / 2)
    (hq : 0 ≤ q) (hη : 0 ≤ η) (hW : W = r * q + η)
    (hk : s * k ≤ 2 * σ * (q + 1) * W - σ * r * q * (q + 1) + 2 * s * q) :
    s * k ≤ W * (W + s + 2) := by
  have hlin_coeff : 0 ≤ r * (s + 2 - σ) - 2 * s := by
    rcases le_or_gt σ 2 with hσ2 | hσ2
    · have h1 : 0 ≤ (r - 2) * s + r * (2 - σ) :=
        add_nonneg (mul_nonneg (by linarith) hs) (mul_nonneg (by linarith) (by linarith))
      nlinarith
    · have h1 : 0 ≤ (r - σ) * (s + 2 - σ) :=
        mul_nonneg (sub_nonneg.mpr hrσ) (by linarith)
      have h2 : 0 ≤ (σ - 2) * (s / 2 - σ) + s * (s - 4) / 4 :=
        add_nonneg (mul_nonneg (by linarith) (by linarith))
          (div_nonneg (mul_nonneg hs (by linarith)) (by norm_num))
      nlinarith
  have t_q2 : 0 ≤ r * (r - σ) * q ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hrσ)) (sq_nonneg q)
  have t_qη : 0 ≤ 2 * (r - σ) * (q * η) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hrσ)) (mul_nonneg hq hη)
  have t_q : 0 ≤ (r * (s + 2 - σ) - 2 * s) * q := mul_nonneg hlin_coeff hq
  have t_η2 : 0 ≤ η ^ 2 := sq_nonneg η
  have t_η : 0 ≤ (s + 2 - 2 * σ) * η := mul_nonneg (by linarith) hη
  subst hW
  nlinarith

/-- Section 5, Step 3 (`u₀ ≥ u_r ≥ 1`, Subregime 1: `(n + 1) u_r + A ≥ B`):
direct area-factorization proves `(u X + f W)² ≥ s (u² t₀ + 2 u f k + f² t₁)`. -/
theorem step3_subregime1 {u f A B R n U V X W s t₀ t₁ k : ℝ}
    (hu : 0 ≤ u) (hf : 0 ≤ f) (hA : 0 ≤ A)
    (hs : s = 2 * A * B)
    (hX : X = A * R + U) (hW : W = A * n + V)
    (ht0 : B * t₀ ≤ 2 * R * U) (ht1 : B * t₁ ≤ 2 * n * V) (hk : B * k ≤ R * V + n * U) :
    s * (u ^ 2 * t₀ + 2 * u * f * k + f ^ 2 * t₁) ≤ (u * X + f * W) ^ 2 := by
  have p0 : 0 ≤ u ^ 2 * (2 * R * U - B * t₀) := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr ht0)
  have p1 : 0 ≤ f ^ 2 * (2 * n * V - B * t₁) := mul_nonneg (sq_nonneg f) (sub_nonneg.mpr ht1)
  have pm : 0 ≤ 2 * (u * f) * (R * V + n * U - B * k) :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hu hf)) (sub_nonneg.mpr hk)
  have hcomb : B * (u ^ 2 * t₀ + 2 * u * f * k + f ^ 2 * t₁)
      ≤ 2 * (u * R + f * n) * (u * U + f * V) := by
    nlinarith
  have hmul : 2 * A * (B * (u ^ 2 * t₀ + 2 * u * f * k + f ^ 2 * t₁))
      ≤ 4 * A * ((u * R + f * n) * (u * U + f * V)) := by
    nlinarith
  have hsq : 0 ≤ (A * (u * R + f * n) - (u * U + f * V)) ^ 2 := sq_nonneg _
  subst hs hX hW
  nlinarith

/-- Section 5, Step 3 (`u₀ = u_r = 1`, Subregime 2 with `n ≤ s/2 - 2`, `q ≥ 1`):
`W (W + s + 2) ≥ s (2i - 2) + 2 s`. -/
theorem step3_subregime2_A1 {W s n q k : ℝ}
    (hs : 6 ≤ s) (hn1 : 1 ≤ n) (hns : n ≤ s / 2 - 2) (hq1 : 1 ≤ q)
    (hW : n + (s / 2) * q ≤ W) (hk : k ≤ 2 * (n + 1) * q + 2 * n) :
    s * k + 2 * s ≤ W * (W + s + 2) := by
  have hW0 : 0 ≤ n + (s / 2) * q := by
    have : 0 ≤ (s / 2) * q := mul_nonneg (by linarith) (by linarith)
    linarith
  have hWmono : (n + (s / 2) * q) * (n + (s / 2) * q + s + 2) ≤ W * (W + s + 2) := by
    have hd : 0 ≤ (W - (n + (s / 2) * q)) * (W + (n + (s / 2) * q) + s + 2) :=
      mul_nonneg (sub_nonneg.mpr hW) (by linarith)
    nlinarith
  have hq_mono : 0 ≤ (s ^ 2 / 4) * (q ^ 2 - 1) + s * (s / 2 - n - 1) * (q - 1) := by
    have t1 : 0 ≤ (s ^ 2 / 4) * ((q - 1) * (q + 1)) :=
      mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
    have t2 : 0 ≤ s * (s / 2 - n - 1) * (q - 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    nlinarith
  have hn_mono : 0 ≤ (s / 2 - 2 - n) * ((3 * s / 2) - n) :=
    mul_nonneg (sub_nonneg.mpr hns) (by linarith)
  have hsk : s * k ≤ s * (2 * (n + 1) * q + 2 * n) :=
    mul_le_mul_of_nonneg_left hk (by linarith)
  nlinarith

/-- Section 5, Step 4a (shortfall estimate): `K₁` cancels identically via
`2 (q + 1) R₁ q + r_K q (q + 1) = (s + Δ) q (q + 1)`, yielding
`s (2i - 2) - X W ≤ r₀ (s - 2 - r₀) - (s Δ (q² + q) + 2 s (c_K - 1 + δ_n)) - W ΔX`. -/
theorem exactShortfallIdentity {s K₁ Δ R₁ r_K c_K δ_n n q r₀ W X ΔX i_sum : ℝ}
    (hs_pos : 0 ≤ s)
    (hR₁ : R₁ = K₁ + Δ)
    (hs_rel : 2 * K₁ + Δ + r_K = s)
    (hn : n = W - R₁ * q - (c_K - 1 + δ_n))
    (hW : W = s * q + r₀)
    (hX : X = W + s + 2 + ΔX)
    (hi : i_sum ≤ (n + 1) + q * (W - R₁ * q + 1) - r_K * q * (q + 1) / 2) :
    s * (2 * i_sum - 2) - X * W
      ≤ r₀ * (s - 2 - r₀) - (s * Δ * (q ^ 2 + q) + 2 * s * (c_K - 1 + δ_n)) - W * ΔX := by
  have hsi : s * (2 * i_sum - 2)
      ≤ s * (2 * ((n + 1) + q * (W - R₁ * q + 1) - r_K * q * (q + 1) / 2) - 2) := by
    have : 2 * i_sum - 2 ≤ 2 * ((n + 1) + q * (W - R₁ * q + 1) - r_K * q * (q + 1) / 2) - 2 := by
      linarith
    exact mul_le_mul_of_nonneg_left this hs_pos
  have hident : s * (2 * ((n + 1) + q * (W - R₁ * q + 1) - r_K * q * (q + 1) / 2) - 2) - X * W
      = r₀ * (s - 2 - r₀) - (s * Δ * (q ^ 2 + q) + 2 * s * (c_K - 1 + δ_n)) - W * ΔX := by
    subst hX hW hn hR₁
    linear_combination -q * (q + 1) * s * hs_rel
  linarith

/-- Section 5, Step 4b (inner square identity):
for `B₀ = c̃₁ + c₂` and `2 c̃₁ + c₂ = s`, evaluating `(W - s n (1 + c₂ u_*) / B₀)² - s c₂ n² u_*²`
at `u_* = (s n - B₀ W) / (c̃₁² n)` collapses identically to `((s n - B₀ W) / c̃₁)²`. -/
theorem innerSquareIdentity {W s n c₁ c₂ B₀ u_star : ℝ}
    (hc₁ : c₁ ≠ 0) (hn : n ≠ 0) (hB₀_ne : B₀ ≠ 0)
    (hB₀ : B₀ = c₁ + c₂) (hs : s = 2 * c₁ + c₂)
    (hu : u_star = (s * n - B₀ * W) / (c₁ ^ 2 * n)) :
    (W - s * n * (1 + c₂ * u_star) / B₀) ^ 2 - s * c₂ * n ^ 2 * u_star ^ 2
      = ((s * n - B₀ * W) / c₁) ^ 2 := by
  subst hu hB₀ hs
  field_simp
  ring

/-- The shortfall forces enough capacity in the first group of bands.
The last band satisfies `t ≤ 2c + δ` by bisection and `c₂ = min(t,2c)`.
In particular `k + δ` is no greater than either first-group side capacity. -/
theorem firstGroupCapacity {s k δ t c a : ℝ}
    (hs : 3 ≤ s) (hk : 1 ≤ k) (hc : 1 ≤ c) (hδ : 0 ≤ δ)
    (ht : t ≤ 2 * c + δ) (hsize : s = 2 * k + δ + t)
    (hshort : 2 * (c - 1 + δ) * s < a * (s - 2 - a)) :
    k + δ ≤ 2 * k ∧ s ≤ 2 * (k + δ) + min t (2 * c) := by
  have hlarge : 4 * (2 * (c - 1 + δ)) < s := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ s by linarith)
    nlinarith only [hshort, hs, sq_nonneg (2 * a - (s - 2))]
  constructor
  · linarith
  · rw [← sub_le_iff_le_add']
    exact le_min (by linarith) (by linarith)

/-- Step 4b gives `b = √(W²−st₁) ≥ a−Z/(s−c₂)`. The lower bound
`Z ≥ γs` lets us subtract `γ` from the factor `Y` in the product. -/
theorem adjustedInnerMargin {s c₂ a γ Z σ Y b : ℝ}
    (hs : 0 < s) (hsc : c₂ < s) (hc : 0 ≤ c₂) (hc' : c₂ ≤ γ + 2)
    (ha : 0 < a) (hγ : 0 ≤ γ) (hY : Y = s - 2 - a)
    (hZ : γ * s ≤ Z) (hσ : σ ≤ a * Y - Z) (hσ0 : 0 < σ)
    (hb : a - Z / (s - c₂) ≤ b) :
    γ < Y ∧ σ ≤ (Y - γ) * b := by
  have hgY : γ < Y := by
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [hZ, hσ, hσ0, mul_le_mul_of_nonneg_left
      (show a ≤ s by
        have : 0 < Y := pos_of_mul_pos_right (by nlinarith) ha.le
        linarith) hγ]
  have hsc' : 0 < s - c₂ := sub_pos.mpr hsc
  have hquot : γ ≤ Z / (s - c₂) :=
    (le_div_iff₀ hsc').mpr (by nlinarith [mul_nonneg hc hγ])
  refine ⟨hgY, le_trans ?_ (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hgY.le))⟩
  have hid := mul_div_cancel₀ Z hsc'.ne'
  have hmul := mul_le_mul_of_nonneg_right hc' (hγ.trans hquot)
  subst Y
  linarith only [hid, hmul, mul_le_mul_of_nonneg_left hquot ha.le, hσ]

/-- Section 5, Step 4c. Outer decomposition of `2(X² - s t₀)`. -/
theorem outerDecomposition {X W s ΔX cardS i_sum t₀ : ℝ}
    (hX : X = W + s + 2 + ΔX)
    (ht₀ : t₀ = cardS + i_sum - 2) :
    2 * (X ^ 2 - s * t₀)
      = (X * (X + s + 2) - s * (2 * cardS - 2)) - (s * (2 * i_sum - 2) - X * W) + X * ΔX := by
  subst hX ht₀
  ring

/-! ### Step 4c with the excess retained

Here `a = r₀`, `t = r_K`, `c = c_K`, `δ = Δ`, `D = ΔX`, and `n = |S|`. The row
estimates, bisection inequalities and shortfall bound are inputs. We work
with `s E` to avoid dividing by `s`.
-/

/-- The uncapped sum of the row bounds, with the initial row counted separately. -/
noncomputable def rowEnvelope (X s t δ q Q : ℝ) : ℝ :=
  let R := (s - t - δ) / 2 + δ
  X - R * q - (s - t) + 1 + Q * (X - R * Q + 1) - t * Q * (Q + 1) / 2

/-- The numerator of the outer comparison, using the Step 4c decomposition. -/
def outerNumerator (X s D a n σ : ℝ) : ℝ :=
  X * (X + s + 2) - s * (2 * n - 2) - σ + X * D - 2 * (s - 2 - a) ^ 2

/-- At width `q + 2 + m` the mixed term in `m D` is absorbed by two squares. -/
theorem retainedWideRows {s t c q a δ D m X n σ : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (hc : 1 ≤ c) (hq : 1 ≤ q)
    (ha : 0 ≤ a) (has : a ≤ s - 3) (hδ : 0 ≤ δ) (hD : 0 ≤ D) (hm : 0 ≤ m)
    (hX : X = s * q + a + s + 2 + D)
    (hσ : σ ≤ a * (s - 2 - a) - s * δ * q * (q + 1) - 2 * s * (c - 1) - (s * q + a) * D)
    (hn : n ≤ rowEnvelope X s t δ q (q + 2 + m)) :
    0 ≤ outerNumerator X s D a n σ := by
  have hq' : 0 ≤ q - 1 := by linarith
  have hc' : 0 ≤ c - 1 := by linarith
  have has' : 0 ≤ s - 3 - a := by linarith
  have hrow := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2 * s by positivity)
  have hmain : 0 ≤
      s * (2 * (c - 1) + 4 * δ + 2 * δ * q * (q + 3) + δ * m ^ 2 +
        m * (2 * (s - 3 - a) + t + 4 * δ + 2 * δ * q)) +
      (s * m - D) ^ 2 + D ^ 2 + D * (4 * a + 8 + 2 * s * (q - 1)) := by
    positivity
  unfold outerNumerator
  unfold rowEnvelope at hrow
  subst X
  linarith only [hmain, hrow, hσ]

/-- At width `q + 1` we use the total number of rows as a bound on
the first level set. This makes a signed correction `k−t`. -/
theorem retainedNarrowRows {s t c q a δ D X n σ k : ℝ}
    (hs : 0 < s) (ht : t ≤ 2 * c + δ) (hq : 1 ≤ q)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    (hk : k = (s - t - δ) / 2)
    (hX : X = s * q + a + s + 2 + D)
    (hσ : σ ≤ a * (s - 2 - a) - s * δ * q * (q + 1) - 2 * s * (c - 1) - (s * q + a) * D)
    (hn : n ≤ rowEnvelope X s t δ q (q + 1) - (k - t)) :
    s * (2 * a - 6 * c + 2 * δ + 4) ≤ outerNumerator X s D a n σ := by
  have hq' : 0 ≤ q - 1 := by linarith
  have ht' : 0 ≤ 2 * c + δ - t := by linarith
  have hextra : 0 ≤ 2 * D ^ 2 + D * (4 * a + 8 + 2 * q * s) +
      2 * s * δ * (q - 1) * (q + 3) := by positivity
  have hu := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2 * s by positivity)
  unfold outerNumerator
  unfold rowEnvelope at hu
  subst X k
  linarith only [hu, hextra, hσ, mul_nonneg hs.le ht']

/-- An even integer lower bound `L` that is strictly negative is at most `−2`.
These are the two consequences used to estimate the outer margin. -/
theorem negativeBound {a c δ γ L : ℤ} (hδ : 0 ≤ δ)
    (hγ : γ = 2 * (c - 1 + δ)) (ha : γ + 1 ≤ a)
    (hL : L = 2 * a - 6 * c + 2 * δ + 4) (hneg : L < 0) :
    -γ ≤ L ∧ 2 * a ≤ 3 * γ := by
  omega

/-- For a negative lower bound the shortfall forces `Y > 2s/3`.
Here `A = X² - s t₀` and the retained row estimate is `2A ≥ 2Y²−sγ`. -/
theorem adjustedOuterMargin {a γ s Y A : ℝ}
    (ha : 0 < a) (hγ : 0 ≤ γ) (hY : γ ≤ Y) (hsize : 2 * a ≤ 3 * γ)
    (hshort : γ * s < a * Y) (hE : 2 * Y ^ 2 - s * γ ≤ 2 * A) :
    (Y - γ) ^ 2 ≤ A := by
  have hg : 0 < γ := by linarith
  have hwidth : 2 * s < 3 * Y := by
    apply lt_of_mul_lt_mul_left _ hg.le
    linarith only [hshort, mul_le_mul_of_nonneg_right hsize (hγ.trans hY)]
  linarith only [hE, mul_le_mul_of_nonneg_left hY hγ,
    mul_le_mul_of_nonneg_left hwidth.le hγ, mul_nonneg (hγ.trans hY) hγ]

/-- The two outer row estimates, together with the geometric shortfall
and inner square estimates, imply the full interpolation margin. -/
theorem terminalProduct {s c₂ a γ Z σ Y A b : ℝ}
    (hs : 0 < s) (hsc : c₂ < s) (hc : 0 ≤ c₂) (hc' : c₂ ≤ γ + 2)
    (ha : 0 < a) (hγ : 0 ≤ γ) (hY : Y = s - 2 - a)
    (hZ : γ * s ≤ Z) (hσ : σ ≤ a * Y - Z) (hσ0 : 0 < σ)
    (hb : a - Z / (s - c₂) ≤ b)
    (hrows : Y ^ 2 ≤ A ∨ (2 * a ≤ 3 * γ ∧ 2 * Y ^ 2 - s * γ ≤ 2 * A)) :
    σ ^ 2 ≤ A * b ^ 2 := by
  obtain ⟨hgY, hprod⟩ := adjustedInnerMargin hs hsc hc hc' ha hγ hY hZ hσ hσ0 hb
  have hout : (Y - γ) ^ 2 ≤ A := by
    rcases hrows with hw | ⟨hsize, hE⟩
    · nlinarith [mul_nonneg hγ (sub_nonneg.mpr hgY.le)]
    · exact adjustedOuterMargin ha hγ hgY.le hsize (by linarith) hE
  have hw := pow_le_pow_left₀ hσ0.le hprod 2
  rw [mul_pow] at hw
  exact hw.trans (mul_le_mul_of_nonneg_right hout (sq_nonneg b))

/-- Step 3 with `A ≥ 3/2` and `u₀ ≥ 2`. The constant and linear
coefficients remaining after substitution in `F(u₀ n)/n` are positive. -/
theorem step3Coefficients {A u : ℝ} (hA : 3 / 2 ≤ A) (hu : 2 ≤ u) :
    0 < 2 * A * (u - 2) + u ^ 2 - 4 * A * (u - A) ∧
    0 < 2 * A * (1 + A) * (u - 2) + 2 * u - 4 * A * (u - A) := by
  constructor
  · nlinarith [sq_nonneg (u - A)]
  · have h := mul_nonneg (show 0 ≤ u - 2 by linarith)
        (show 0 ≤ A ^ 2 - A + 1 by nlinarith [sq_nonneg (A - 1)])
    nlinarith [sq_nonneg (A - 1)]

/-- Higher-dimensional disproof certificate 1 (`d = 3`, `A_64` and `64 Δ₃`):
`|T_A| = 64² = 4096 = 16³`, `|T_B| = 1`, `|M_{2,1}| + |M_{1,2}| ≤ 4 * 64 = 256`,
giving `‖M‖ ≤ 4865 < 4913 = (16 + 1)³`. -/
theorem counterexample3D_m64 (M21 M12 : ℕ) (hLP : M21 + M12 ≤ 4 * 64) :
    64 ^ 2 + 3 * (M21 + M12) + 1 < (16 + 1) ^ 3 := by
  omega

/-- Higher-dimensional disproof certificate 2 (`d = 3`, `A_{1000, 10}` and `B_magic`):
`|T_A| = 1000² = 100³`, `|T_B| = 1`, `|M_{2,1}| ≤ 6 * 1000`, `|M_{1,2}| ≤ 4 * 1000 + 4`,
giving `‖M‖ ≤ 1030013 < 1030301 = (100 + 1)³`. -/
theorem counterexample3D_m1000 (M21 M12 : ℕ)
    (h21 : M21 ≤ 6 * 1000) (h12 : M12 ≤ 4 * 1000 + 4) :
    1000 ^ 2 + 3 * (M21 + M12) + 1 < (100 + 1) ^ 3 := by
  omega

/-- Higher-dimensional disproof certificate 3 (`d = 3`, `A_3375` and `20250 Δ₃` via Disjoint-Projection + 2D Euler):
`|T_A| = 3375² = 225³`, `|T_B| = 1`, `|M_{1,2}| ≤ 4 * 3375 + 1`, `|M_{2,1}| ≤ 10 * 3375 - 1`,
giving `‖M‖ ≤ 11532376 < 11543176 = (225 + 1)³`. -/
theorem counterexample3D_disjointProj_m3375 (M21 M12 : ℕ)
    (h12 : M12 ≤ 4 * 3375 + 1) (h21 : M21 ≤ 10 * 3375 - 1) :
    3375 ^ 2 + 3 * (M21 + M12) + 1 < (225 + 1) ^ 3 := by
  omega

/-- Exact Deficit Decomposition connecting Conjecture 1 to Conjecture 5:
`τ(A + B) - (√τ(A) + √τ(B))² = 2(|M_{11}| - √(τ(A)τ(B))) + b_omit + 2 i_omit`. -/
theorem conj1_deficit_decomposition {rtA rtB M11 b_omit i_omit τAB : ℝ}
    (hτAB : τAB = rtA ^ 2 + rtB ^ 2 + 2 * M11 + b_omit + 2 * i_omit) :
    τAB - (rtA + rtB) ^ 2 = 2 * (M11 - rtA * rtB) + b_omit + 2 * i_omit := by
  subst hτAB
  ring

#print axioms interpFromCross
#print axioms interpFromMargin
#print axioms step2_ur_zero_cross
#print axioms step3_subregime1
#print axioms step3_subregime2_A1
#print axioms exactShortfallIdentity
#print axioms innerSquareIdentity
#print axioms firstGroupCapacity
#print axioms adjustedInnerMargin
#print axioms outerDecomposition
#print axioms retainedWideRows
#print axioms retainedNarrowRows
#print axioms negativeBound
#print axioms adjustedOuterMargin
#print axioms terminalProduct
#print axioms step3Coefficients
#print axioms counterexample3D_m64
#print axioms counterexample3D_m1000
#print axioms counterexample3D_disjointProj_m3375
#print axioms conj1_deficit_decomposition

end PlanarTriangulation.MixedSubdivision.HollowTerminalInterpolation
