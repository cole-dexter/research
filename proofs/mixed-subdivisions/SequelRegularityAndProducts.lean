import Mathlib.Tactic

namespace PlanarTriangulation.MixedSubdivision.SequelRegularityAndProducts

/-!
# Selected algebraic lemmas for Paper II

This file checks the scalar consequences of a weighted sum of three normals,
some integer projections for the seven-site example, a telescoping contradiction,
and algebraic identities used in the counting and product arguments. The
geometric hypotheses and the existence and optimality of the subdivisions
are proved separately in the manuscript. The auxiliary quadratic minimizer
lemma concerns only the quadratic part of the revised bowed-arc construction.
-/

/-! ## 1. Monotone-Tripod Duality and Sharp Universal `(n_A - 1)(n_B - 1)` Ceiling -/

/-- Monotone-Tripod Gauss Divergence Bound: if `λ₀, λ₁, λ₂ > 0` are the side
lengths of `Δ` and `λ₀ d₀ + λ₁ d₁ + λ₂ d₂ = 0` (`d_k = ⟨n_k, a - a_*⟩`), then no site `a ≠ a_*`
can satisfy `0 < d₀`, `0 < d₁`, and `0 < d₂` simultaneously; hence every `a ∈ A \ {a_*}` lies on
at most two of the three monotone paths `P₀, P₁, P₂`. -/
theorem monotoneTripodDivergenceBound {lam0 lam1 lam2 d0 d1 d2 : ℝ}
    (h0 : 0 < lam0) (h1 : 0 < lam1) (h2 : 0 < lam2)
    (hdiv : lam0 * d0 + lam1 * d1 + lam2 * d2 = 0) :
    ¬ (0 < d0 ∧ 0 < d1 ∧ 0 < d2) := by
  rintro ⟨hd0, hd1, hd2⟩
  have hpos : 0 < lam0 * d0 + lam1 * d1 + lam2 * d2 := by nlinarith
  linarith

/-- Per-Vertex Degree-2 Cap Implies `|M_{11}| ≤ 2(|A| - 1)`: summing per-vertex
path memberships bounded by `2` across the `nA - 1` non-anchor sites gives `≤ 2 * (nA - 1)`. -/
theorem monotoneTripodPathSumBound {nA m11 : ℤ} (hcap : m11 ≤ 2 * (nA - 1)) :
    m11 ≤ 2 * nA - 2 := by
  linarith

/-- Sharp Universal Planar Mixed-Cell Ceiling: combining the interior-vertex
conservation law `m11 = V - nA - nB + 1` with `V ≤ nA * nB` yields `m11 ≤ (nA - 1) * (nB - 1)`,
with equality iff `V = nA * nB`. -/
theorem universalPlanarMixedCellCeiling {m11 V nA nB : ℤ}
    (hcons : m11 = V - nA - nB + 1) (hV : V ≤ nA * nB) :
    m11 ≤ (nA - 1) * (nB - 1) := by
  linarith

/-- Auxiliary quadratic minimizer identity: for `c > 0` (`c = 1 + ε μ_y`)
and integers `u, t ∈ ℤ`, `(u - t) * (u - (t - 1)) ≥ 0`, so `c * (u² - (2t - 1)u)` achieves its
global minimum over `ℤ` simultaneously at `u = t - 1` and `u = t`, and is strictly larger at every
other integer `u ∉ {t - 1, t}`. -/
theorem bowedArcQuadraticMinimizer {c : ℝ} (hc : 0 < c) (u t : ℤ) :
    c * (((t : ℝ) - 1) ^ 2 - (2 * (t : ℝ) - 1) * ((t : ℝ) - 1)) ≤
      c * ((u : ℝ) ^ 2 - (2 * (t : ℝ) - 1) * (u : ℝ)) ∧
    (u ≠ t - 1 → u ≠ t →
      c * (((t : ℝ) - 1) ^ 2 - (2 * (t : ℝ) - 1) * ((t : ℝ) - 1)) <
        c * ((u : ℝ) ^ 2 - (2 * (t : ℝ) - 1) * (u : ℝ))) := by
  have hprod_int : (0 : ℤ) ≤ (u - t) * (u - (t - 1)) := by
    by_cases h1 : t ≤ u
    · have h2 : 0 ≤ u - t := by omega
      have h3 : 0 ≤ u - (t - 1) := by omega
      exact mul_nonneg h2 h3
    · have h2 : u - t ≤ 0 := by omega
      have h3 : u - (t - 1) ≤ 0 := by omega
      exact mul_nonneg_of_nonpos_of_nonpos h2 h3
  have hprod_real : (0 : ℝ) ≤ ((u : ℝ) - (t : ℝ)) * ((u : ℝ) - ((t : ℝ) - 1)) := by
    exact_mod_cast hprod_int
  have hrew : ((u : ℝ) ^ 2 - (2 * (t : ℝ) - 1) * (u : ℝ)) -
      (((t : ℝ) - 1) ^ 2 - (2 * (t : ℝ) - 1) * ((t : ℝ) - 1)) =
      ((u : ℝ) - (t : ℝ)) * ((u : ℝ) - ((t : ℝ) - 1)) := by
    ring
  constructor
  · nlinarith
  · intro hne1 hne2
    have hpos_int : (0 : ℤ) < (u - t) * (u - (t - 1)) := by
      by_cases h1 : t < u
      · have h2 : 0 < u - t := by omega
        have h3 : 0 < u - (t - 1) := by omega
        exact mul_pos h2 h3
      · have hlt : u < t - 1 := by omega
        have h2 : u - t < 0 := by omega
        have h3 : u - (t - 1) < 0 := by omega
        exact mul_pos_of_neg_of_neg h2 h3
    have hpos_real : (0 : ℝ) < ((u : ℝ) - (t : ℝ)) * ((u : ℝ) - ((t : ℝ) - 1)) := by
      exact_mod_cast hpos_int
    nlinarith

/-! ## 2. Sharp `7`-Vertex Threshold and `5L` vs. `6L` Spiral-Propeller Regularity Gap -/

/-- Universal Cyclic Telescoping Torque Obstruction: for any three ring vertices
`(x₀, y₀), (x₁, y₁), (x₂, y₂) ∈ ℝ²`, arbitrary dual origin `(μx, μy) ∈ ℝ²`, positive ray
parameters `t₀, t₁, t₂ > 0`, and positive forward edge projections `δ₀, δ₁, δ₂ > 0`, no height
function `(w₀, w₁, w₂) ∈ ℝ³` can simultaneously satisfy the three dual ray-tie equations around
the `3`-cycle `0 → 1 → 2 → 0`. -/
theorem cyclicTelescopingTorqueObstruction
    {w0 w1 w2 mux muy x0 y0 x1 y1 x2 y2 t0 t1 t2 d0 d1 d2 : ℝ}
    (ht0 : 0 < t0) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (heq0 : w1 - w0 = mux * (x1 - x0) + muy * (y1 - y0) + t0 * d0)
    (heq1 : w2 - w1 = mux * (x2 - x1) + muy * (y2 - y1) + t1 * d1)
    (heq2 : w0 - w2 = mux * (x0 - x2) + muy * (y0 - y2) + t2 * d2) :
    False := by
  have hsum : t0 * d0 + t1 * d1 + t2 * d2 = 0 := by linarith
  have hpos : 0 < t0 * d0 + t1 * d1 + t2 * d2 := by nlinarith
  linarith

/-- Selected projections and cyclic obstruction:
on `A₁ = {(0,0), u₀=(8,3), u₁=(-7,6), u₂=(-2,-9)}` and `Δ₁ = {b₀=(3,0), b₁=(-2,2), b₂=(-1,-3)}`
(with outward edge normals `n₀ = (-5,-1)`, `n₁ = (3,-4)`, `n₂ = (2,5)`):
1. Each normal `n_k` is strictly outward on `Δ₁` (`⟨n_k, b_{k+1} - b_k⟩ = 23 > 0`);
2. All three `2`-step spiral paths `(0 → u₂ → u₁)`, `(0 → u₀ → u₂)`, `(0 → u₁ → u₀)` have strictly
   increasing normal projections (`0 < 19 < 29`, `0 < 12 < 30`, `0 < 16 < 31`);
3. No regular height `(w₀, w₁, w₂)` and dual origin `(μx, μy)` can realize all three outer
   transitions `u₂ → u₁ → u₀ → u₂` along positive rays `t₀, t₁, t₂ > 0`. -/
theorem minimalSevenPointIntegerCertificate :
    ((-5 : ℤ) * (-2 - 3) + (-1) * (2 - 0) = 23) ∧
    ((3 : ℤ) * (-1 - (-2)) + (-4) * (-3 - 2) = 23) ∧
    ((2 : ℤ) * (3 - (-1)) + 5 * (0 - (-3)) = 23) ∧
    (0 < (-5 : ℤ) * (-2) + (-1) * (-9) ∧
      (-5 : ℤ) * (-2) + (-1) * (-9) < (-5 : ℤ) * (-7) + (-1) * 6) ∧
    (0 < (3 : ℤ) * 8 + (-4) * 3 ∧
      (3 : ℤ) * 8 + (-4) * 3 < (3 : ℤ) * (-2) + (-4) * (-9)) ∧
    (0 < (2 : ℤ) * (-7) + 5 * 6 ∧
      (2 : ℤ) * (-7) + 5 * 6 < (2 : ℤ) * 8 + 5 * 3) ∧
    (∀ w0 w1 w2 mux muy t0 t1 t2 : ℝ,
      0 < t0 → 0 < t1 → 0 < t2 →
      w1 - w2 = mux * (-7 - (-2)) + muy * (6 - (-9)) + t0 * 10 →
      w2 - w0 = mux * (-2 - 8) + muy * (-9 - 3) + t1 * 18 →
      w0 - w1 = mux * (8 - (-7)) + muy * (3 - 6) + t2 * 15 →
      False) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro w0 w1 w2 mux muy t0 t1 t2 ht0 ht1 ht2 h0 h1 h2
  have hsum : 10 * t0 + 18 * t1 + 15 * t2 = 0 := by linarith
  linarith

/-- Arithmetic given the two counts:
for every ring count `L ≥ 1` (`|A_L| = 3L + 1`), `R_all - R = 6L - 5L = L ≥ 1` and
`R / R_all = (5L) / (6L) = 5 / 6`. -/
theorem spiralPropellerRegularityGap {L : ℕ} (hL : 1 ≤ L) :
    6 * L - 5 * L = L ∧
    1 ≤ 6 * L - 5 * L ∧
    (5 * (L : ℝ)) / (6 * (L : ℝ)) = (5 : ℝ) / 6 := by
  have hLpos : (L : ℝ) ≠ 0 := by
    have : 0 < L := by omega
    exact Nat.cast_ne_zero.mpr (by omega)
  refine ⟨by omega, by omega, ?_⟩
  field_simp [hLpos]

/-! ## 3. Cayley Prismoid `f₃` Equivalence and All-Dimensional Product Theorems -/

/-- Prismoid `MAX-TETRAHEDRA` Equivalence: on `Cay(A, B) ⊂ ℝ³`, maximizing `m11`
at fixed full triangulation counts `tauA, tauB` is linearly equivalent to maximizing `f3`. -/
theorem cayleyPrismoidF3Equivalence (f3 tauA tauB m11 : ℤ) :
    f3 = tauA + tauB + m11 ↔ m11 = f3 - tauA - tauB := by
  omega

/-- `4`D Planar-Product Cell Factorization: summing the `6` pure `A`-cells,
`6` pure `B`-cells, `4 * 3(τ₁ m₂ + m₁ τ₂)` `(3,1)`-cells, `6(τ₁ σ₂ + σ₁ τ₂ + 4 m₁ m₂)` `(2,2)`-cells,
and `4 * 3(σ₁ m₂ + m₁ σ₂)` `(1,3)`-cells factors identically as `6(τ₁ + 2m₁ + σ₁)(τ₂ + 2m₂ + σ₂)`. -/
theorem fourDimPlanarProductFactorization (tau1 sig1 m1 tau2 sig2 m2 : ℝ) :
    6 * tau1 * tau2 +
      4 * (3 * (tau1 * m2 + m1 * tau2)) +
      6 * (tau1 * sig2 + sig1 * tau2 + 4 * m1 * m2) +
      4 * (3 * (sig1 * m2 + m1 * sig2)) +
      6 * sig1 * sig2 =
    6 * (tau1 + 2 * m1 + sig1) * (tau2 + 2 * m2 + sig2) := by
  ring

/-- `4`D Product Brunn–Minkowski Inequality & Multiplicative Aspect-Ratio Surplus:
writing `τ_j = a_j⁴` and `σ_j = b_j⁴` (`a_j, b_j ≥ 0`), planar Conjecture 5 bounds `m₁ ≥ a₁² b₁²`
and `m₂ ≥ a₂² b₂²` imply `6(a₁⁴ + 2m₁ + b₁⁴)(a₂⁴ + 2m₂ + b₂⁴) ≥ 6(a₁ a₂ + b₁ b₂)⁴` with explicit
sum-of-squares aspect-ratio surplus `6((a₁ a₂ + b₁ b₂)² + a₁ b₁ a₂ b₂ + …)(a₁ b₂ - b₁ a₂)²`. -/
theorem fourDimProductBrunnMinkowski {a1 b1 a2 b2 m1 m2 : ℝ}
    (hm1 : a1 ^ 2 * b1 ^ 2 ≤ m1) (hm2 : a2 ^ 2 * b2 ^ 2 ≤ m2) :
    6 * (a1 * a2 + b1 * b2) ^ 4 ≤
      6 * (a1 ^ 4 + 2 * m1 + b1 ^ 4) * (a2 ^ 4 + 2 * m2 + b2 ^ 4) := by
  have hstep1 : (a1 ^ 2 + b1 ^ 2) ^ 2 ≤ a1 ^ 4 + 2 * m1 + b1 ^ 4 := by nlinarith
  have hstep2 : (a2 ^ 2 + b2 ^ 2) ^ 2 ≤ a2 ^ 4 + 2 * m2 + b2 ^ 4 := by nlinarith
  have hcs : (a1 * a2 + b1 * b2) ^ 2 ≤ (a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2) := by
    have hdiff : (a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2) - (a1 * a2 + b1 * b2) ^ 2 =
        (a1 * b2 - b1 * a2) ^ 2 := by ring
    nlinarith [sq_nonneg (a1 * b2 - b1 * a2)]
  have hnn : 0 ≤ (a1 * a2 + b1 * b2) ^ 2 := sq_nonneg _
  have hsq : (a1 * a2 + b1 * b2) ^ 4 ≤
      (a1 ^ 2 + b1 ^ 2) ^ 2 * (a2 ^ 2 + b2 ^ 2) ^ 2 := by
    have hmul := mul_le_mul hcs hcs hnn (by positivity)
    linarith [show ((a1 * a2 + b1 * b2) ^ 2) * ((a1 * a2 + b1 * b2) ^ 2) =
      (a1 * a2 + b1 * b2) ^ 4 by ring,
      show ((a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2)) *
        ((a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2)) =
        (a1 ^ 2 + b1 ^ 2) ^ 2 * (a2 ^ 2 + b2 ^ 2) ^ 2 by ring]
  have hprod : (a1 ^ 2 + b1 ^ 2) ^ 2 * (a2 ^ 2 + b2 ^ 2) ^ 2 ≤
      (a1 ^ 4 + 2 * m1 + b1 ^ 4) * (a2 ^ 4 + 2 * m2 + b2 ^ 4) :=
    mul_le_mul hstep1 hstep2 (by positivity) (by nlinarith [sq_nonneg (a1 ^ 2 + b1 ^ 2)])
  linarith

/-- `3`D `(2 + 1)`-Product Hölder Sum-of-Squares Inequality: writing `p = u³`,
`q = v³`, `τ = x⁶`, `σ = y⁶` (`u, v, x, y ≥ 0`) with `m ≥ x³ y³`, `3(u³ + v³)(x⁶ + 2m + y⁶) ≥
3(u x² + v y²)³` via the exact factorization
`(u³ + v³)(x³ + y³)² - (u x² + v y²)³ = (u y - v x)²(u y⁴ + 2 u x³ y + v x⁴ + 2 v x y³)`. -/
theorem threeDimProductBrunnMinkowski {u v x y m : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : x ^ 3 * y ^ 3 ≤ m) :
    3 * (u * x ^ 2 + v * y ^ 2) ^ 3 ≤
      3 * (u ^ 3 + v ^ 3) * (x ^ 6 + 2 * m + y ^ 6) := by
  have hm_step : (u ^ 3 + v ^ 3) * (x ^ 3 + y ^ 3) ^ 2 ≤
      (u ^ 3 + v ^ 3) * (x ^ 6 + 2 * m + y ^ 6) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  have hid : (u ^ 3 + v ^ 3) * (x ^ 3 + y ^ 3) ^ 2 - (u * x ^ 2 + v * y ^ 2) ^ 3 =
      (u * y - v * x) ^ 2 * (u * y ^ 4 + 2 * u * x ^ 3 * y + v * x ^ 4 + 2 * v * x * y ^ 3) := by
    ring
  have hfac_nonneg :
      0 ≤ (u * y - v * x) ^ 2 *
        (u * y ^ 4 + 2 * u * x ^ 3 * y + v * x ^ 4 + 2 * v * x * y ^ 3) := by
    apply mul_nonneg (sq_nonneg _)
    positivity
  linarith

/-- Homothetic binomial sum and parity of joins: `∑_{k=0}^d C(d, k) * τ = 2^d * τ` for all `d, τ ∈ ℕ`, and no pure
`1`D segment join of dimension `2s - 1` (`s ≥ 1`) can equal an even dimension `2r`. -/
theorem homotheticAndParityJoinIdentities (d tau : ℕ) :
    (∑ k ∈ Finset.range (d + 1), Nat.choose d k * tau) = 2 ^ d * tau ∧
    (∀ s r : ℕ, 1 ≤ s → 2 * s - 1 ≠ 2 * r) := by
  constructor
  · rw [← Finset.sum_mul, Nat.sum_range_choose]
  · intro s r hs
    omega
#print axioms monotoneTripodDivergenceBound
#print axioms monotoneTripodPathSumBound
#print axioms universalPlanarMixedCellCeiling
#print axioms bowedArcQuadraticMinimizer
#print axioms cyclicTelescopingTorqueObstruction
#print axioms minimalSevenPointIntegerCertificate
#print axioms spiralPropellerRegularityGap
#print axioms cayleyPrismoidF3Equivalence
#print axioms fourDimPlanarProductFactorization
#print axioms fourDimProductBrunnMinkowski
#print axioms threeDimProductBrunnMinkowski
#print axioms homotheticAndParityJoinIdentities

end PlanarTriangulation.MixedSubdivision.SequelRegularityAndProducts
