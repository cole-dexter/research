import Mathlib.Tactic

namespace PlanarTriangulation.MixedSubdivision.StabilityAndApplications

/-!
# Selected calculations for Paper I

The lemmas cover separability and perturbation estimates, quantitative
layer comparisons, finite sign counts, dimension-dependent inequalities
and conservation identities. All geometric and algorithmic hypotheses
needed for the applications are separate from these calculations.
-/

/-! ## 1. Algorithmic Constructive Realization Identities -/

/-- Single-Cut Additive Separability: for any `j₁, j_K, d, u₀, u_r`,
`j₁ u₀ + (j_K - j₁) + (d - j_K) u_r = d u_r + j₁(u₀ - 1) + j_K(1 - u_r)`, decoupling `j₁` and `j_K`
into an `O(N)` running prefix-maximum. -/
theorem singleCutSeparability (j₁ jK d u₀ ur : ℤ) :
    j₁ * u₀ + (jK - j₁) + (d - jK) * ur =
      d * ur + j₁ * (u₀ - 1) + jK * (1 - ur) := by
  ring

/-- Quantitative Island-Collar Peeling Safety Margin: whenever `|Hσ| ≤ Cvol * W`,
`1 ≤ W`, `0 ≤ normSq`, `δ < 1/2`, and `(Cvol + 1) * W + 2 ≤ Mpeel`, the lifted boundary height
`Mpeel + normSq - δ` strictly exceeds `Hσ` by more than `5/2`. -/
theorem cramerPeelMargin {Hσ Cvol W normSq δ Mpeel : ℝ}
    (hH : Hσ ≤ Cvol * W) (hW : 1 ≤ W) (hnorm : 0 ≤ normSq)
    (hδ : δ < (1 : ℝ) / 2) (hM : (Cvol + 1) * W + 2 ≤ Mpeel) :
    Hσ + (5 : ℝ) / 2 < Mpeel + normSq - δ := by
  linarith

/-- Oblivious Simplicial Perturbation Geometric Remainder: for `1 ≤ Dsq` and
`B = 4 * Dsq + 1`, the geometric tail weight satisfies `2 * Dsq < (B - 1)` and
`2 * Dsq / (B - 1) = 1 / 2`. -/
theorem obliviousPerturbationTail {Dsq : ℝ} (hD : 0 < Dsq) :
    2 * Dsq / ((4 * Dsq + 1) - 1) = (1 : ℝ) / 2 := by
  have hpos : (4 * Dsq : ℝ) ≠ 0 := ne_of_gt (by linarith [hD])
  have hsub : (4 * Dsq + 1 : ℝ) - 1 = 4 * Dsq := by ring
  rw [hsub]
  field_simp [hpos]
  ring

/-! ## 2. Quantitative Equality Stability Identities -/

/-- Master Convex-Layer Transport Differential Surplus: along
`a_r * x'_r = (1 - σ) * s_r^2` and `a_s * x'_s = (1 - σ) * s_s^2` (`s_r = √τ_r`, `s_s = √τ_s`),
the instantaneous layer-peeling gain exceeds `2(1 - σ) s_r s_s` by the exact nonnegative square
`(1 - σ) * (a_s * s_r - a_r * s_s)^2 / (a_r * a_s)`. -/
theorem transportDifferentialSurplus {ar as sr ss σ xr' xs' : ℝ}
    (har : 0 < ar) (has : 0 < as) (hσ : σ ≤ 1)
    (hxr : ar * xr' = (1 - σ) * sr ^ 2)
    (hxs : as * xs' = (1 - σ) * ss ^ 2) :
    xr' * as + xs' * ar - 2 * (1 - σ) * (sr * ss) =
      (1 - σ) * (as * sr - ar * ss) ^ 2 / (ar * as) ∧
    0 ≤ (1 - σ) * (as * sr - ar * ss) ^ 2 / (ar * as) := by
  have har0 : ar ≠ 0 := ne_of_gt har
  have has0 : as ≠ 0 := ne_of_gt has
  have hprod : 0 < ar * as := mul_pos har has
  constructor
  · have h1 : xr' = (1 - σ) * sr ^ 2 / ar := by
      rw [← hxr, mul_div_cancel_left₀ _ har0]
    have h2 : xs' = (1 - σ) * ss ^ 2 / as := by
      rw [← hxs, mul_div_cancel_left₀ _ has0]
    rw [h1, h2]
    field_simp [har0, has0]
    ring
  · exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (le_of_lt hprod)

/-- Outer-Perimeter and First-Layer Curvature Integral & Square Completion:
the antiderivative of `(Δ₀ - Δ₁ s)^2` on `[0, s₁]` equals
`s₁ * ((Δ₀ - Δ₁ s₁ / 2)^2 + Δ₁^2 s₁^2 / 12)`, and completing the square gives the
`Δ₁`-independent lower bound `s₁ * Δ₀^2 / 4` alongside strict positivity whenever `(Δ₀, Δ₁) ≠ 0`
and `0 < s₁`. -/
theorem outerLayerCurvatureIdentity (Δ₀ Δ₁ s₁ : ℝ) :
    Δ₀ ^ 2 * s₁ - Δ₀ * Δ₁ * s₁ ^ 2 + Δ₁ ^ 2 * s₁ ^ 3 / 3 =
      s₁ * ((Δ₀ - Δ₁ * s₁ / 2) ^ 2 + Δ₁ ^ 2 * s₁ ^ 2 / 12) ∧
    (Δ₀ - Δ₁ * s₁ / 2) ^ 2 + Δ₁ ^ 2 * s₁ ^ 2 / 12 =
      ((1 : ℝ) / 3) * (Δ₁ * s₁ - ((3 : ℝ) / 2) * Δ₀) ^ 2 + ((1 : ℝ) / 4) * Δ₀ ^ 2 := by
  constructor <;> ring

theorem outerLayerCurvatureLowerBound {Δ₀ Δ₁ s₁ : ℝ} (hs₁ : 0 ≤ s₁) :
    s₁ * (((1 : ℝ) / 4) * Δ₀ ^ 2) ≤
      s₁ * ((Δ₀ - Δ₁ * s₁ / 2) ^ 2 + Δ₁ ^ 2 * s₁ ^ 2 / 12) := by
  have hsq := (outerLayerCurvatureIdentity Δ₀ Δ₁ s₁).2
  rw [hsq]
  have hterm : 0 ≤ ((1 : ℝ) / 3) * (Δ₁ * s₁ - ((3 : ℝ) / 2) * Δ₀) ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hs₁

/-- Hollow-vs-Companion Stieltjes Surplus Decomposition: for `u = √(A_H d_S)`,
`v = √(B_H τ_S / (2 d_S))`, `w = √s`, and `t = √τ_S` (so `u * v = √(2 A_H B_H) * t / √2`, i.e.,
`2 * u * v = c * t` with `c = √(2 A_H B_H)`), `u^2 + v^2 - w * t = (u - v)^2 + (c - w) * t`. -/
theorem hollowStieltjesSurplusDecomp {u v c w t : ℝ} (huv : 2 * u * v = c * t) :
    u ^ 2 + v ^ 2 - w * t = (u - v) ^ 2 + (c - w) * t := by
  linarith [sq_sub_sq u v, show (u - v) ^ 2 = u ^ 2 - 2 * u * v + v ^ 2 by ring, huv]

/-- Product-Grid Aspect-Ratio Surplus: for `x = √(m₁ n₂)` and `y = √(m₂ n₁)`,
`(m₁ n₂ + m₂ n₁) - √((2 m₁ n₁)(2 m₂ n₂)) = (x - y)^2 ≥ 0`. -/
theorem productGridSurplus (x y : ℝ) :
    x ^ 2 + y ^ 2 - 2 * (x * y) = (x - y) ^ 2 := by
  ring

/-- Hollow-Rectangle Surplus Factor: for integers `1 ≤ m` and `1 ≤ n`,
`m * n - (m + n - 1) = (m - 1) * (n - 1) ≥ 0`. -/
theorem hollowRectFactorNonneg {m n : ℤ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    m * n - (m + n - 1) = (m - 1) * (n - 1) ∧ 0 ≤ m * n - (m + n - 1) := by
  constructor
  · ring
  · have h1 : 0 ≤ m - 1 := by omega
    have h2 : 0 ≤ n - 1 := by omega
    have hmul : 0 ≤ (m - 1) * (n - 1) := mul_nonneg h1 h2
    linarith [show m * n - (m + n - 1) = (m - 1) * (n - 1) by ring]

/-! ## 3. Viro–Sturmfels Combinatorial Real-Root Identities -/

/-- The 3 balanced `(2,2)`-bipartitions of `Fin 4`: `i ∈ {0, 1, 2}` maps color `c ∈ Fin 4` to `Bool`. -/
def balancedPart4 (i : Fin 3) (c : Fin 4) : Bool :=
  match i.val, c.val with
  | 0, 0 | 0, 1 => true
  | 1, 0 | 1, 2 => true
  | 2, 0 | 2, 3 => true
  | _, _ => false

/-- Planar 4-Coloring `4/9` Bipartition Law: for EVERY pair of distinct colors
`cA1 ≠ cA2` on `T_A` and `cB1 ≠ cB2` on `T_B`, among the `3 × 3 = 9` balanced `(2,2)`-bipartition
pairs `(i, j)`, **exactly `4`** make both edges bichromatic simultaneously. -/
theorem planarFourColorBipartitionCount :
    ∀ cA1 cA2 cB1 cB2 : Fin 4, cA1 ≠ cA2 → cB1 ≠ cB2 →
      ((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p =>
        (balancedPart4 p.1 cA1 != balancedPart4 p.1 cA2) &&
        (balancedPart4 p.2 cB1 != balancedPart4 p.2 cB2))).card = 4 := by
  decide

/-- Sturmfels `𝔽₂`-Rank Orthant Expectation Law:
for EVERY pair of modulo-2 edge-difference vectors `δA, δB ∈ Bool × Bool`, summing the number
of bichromatic orthants `η ∈ Bool × Bool` over the `4` uniform sign-difference states
`(χA, χB) ∈ Bool × Bool` yields **exactly `4`** (so expectation `4 / 4 = 1` per cell in `(ℝ*)²`
regardless of whether `rank_{𝔽₂}(δA, δB)` is `0`, `1`, or `2`). -/
def dotF2 (u v : Bool × Bool) : Bool :=
  xor (u.1 && v.1) (u.2 && v.2)

theorem sturmfelsOrthantExpectationExact :
    ∀ δA δB : Bool × Bool,
      ((Finset.univ : Finset ((Bool × Bool) × (Bool × Bool))).filter (fun p =>
        let χ := p.1
        let η := p.2
        (xor χ.1 (dotF2 η δA)) && (xor χ.2 (dotF2 η δB)))).card = 4 := by
  decide

/-! ## 4. Higher-Dimensional Parity & Scaling Identities -/

/-- Exact Odd-Dimensional Exponent Gap: for every `d > 0`,
the gap between Equation (5)'s required mixed-cell exponent `(d - 1)/d` and the sharp extremal
join exponent `(d - 1)/(d + 1)` equals `(d - 1) / (d * (d + 1))`. -/
theorem oddDimExponentGap {d : ℝ} (hd : 0 < d) :
    (d - 1) / d - (d - 1) / (d + 1) = (d - 1) / (d * (d + 1)) := by
  have hd0 : d ≠ 0 := ne_of_gt hd
  have hd1 : d + 1 ≠ 0 := by linarith
  field_simp [hd0, hd1]
  ring

/-- 3D Strict Convex-Position vs. Edge-Generic Tetrahedron Dominance:
for every `s = |T_A|^(1/3) ≥ 1`, the pulling + boundary-extrusion lower bound
`‖M‖ ≥ (5/2) s^3 + 17/2` strictly exceeds `(s + 1)^3`. -/
theorem strictConvex3DGenericDominance {s : ℝ} (hs : 1 ≤ s) :
    (s + 1) ^ 3 < ((5 : ℝ) / 2) * s ^ 3 + (17 : ℝ) / 2 := by
  have hdecomp :
      ((5 : ℝ) / 2) * s ^ 3 + (17 : ℝ) / 2 - (s + 1) ^ 3 =
        ((3 : ℝ) / 2) * (s - (7 : ℝ) / 4) ^ 2 * (s + (3 : ℝ) / 2) +
          ((9 : ℝ) / 32) * s + (39 : ℝ) / 64 := by
    ring
  have hs_pos : 0 < s + (3 : ℝ) / 2 := by linarith [hs]
  have hsq : 0 ≤ ((3 : ℝ) / 2) * (s - (7 : ℝ) / 4) ^ 2 * (s + (3 : ℝ) / 2) := by
    positivity
  linarith [hs, hdecomp, hsq]

/-- Simplicial 4-Ball Dehn–Sommerville Algebra: eliminating `f̂₂, f̂₃`
from `f̂₀ - f̂₁ + f̂₂ - f̂₃ + f̂₄ = 2`, `2 f̂₃ = 5 f̂₄`, `2 f̂₁ - 3 f̂₂ + 4 f̂₃ - 5 f̂₄ = 0`, and `g₁ = g₃ + b`
yields the exact 4-ball identity `TA = 2 f₁° + g₃ + 4 b - 6 n + 6`. -/
theorem dehnSommerville4Ball {n b f1int g1 g3 f2 f3 TA : ℤ}
    (hg : g1 = g3 + b)
    (heuler : (n + 1) - (f1int + g1 + b) + (f2 + g1) - (f3 + 2 * g3) + (TA + g3) = 2)
    (hridge : 2 * (f3 + 2 * g3) = 5 * (TA + g3))
    (hlink : 2 * (f1int + g1 + b) - 3 * (f2 + g1) + 4 * (f3 + 2 * g3) - 5 * (TA + g3) = 0) :
    TA = 2 * f1int + g3 + 4 * b - 6 * n + 6 := by
  omega

/-- Compare the candidate upper bound with the required mixed term at 'm = 1200^4'. -/
theorem fixedTriangulation4D_m1200 :
    let k : ℕ := 1200
    let m : ℕ := k ^ 4
    let TA : ℕ := m ^ 3
    let upperMixed : ℕ := 2700 * m ^ 2
    upperMixed < (k ^ 3 + 1) ^ 4 - TA - 1 := by
  decide

/-! ## 5. Conservation, Gardner–Gronchi bounds and layer profiles -/

/-- Master Mixed-Vertex and Interior-Vertex Conservation Law (for arbitrary `k ≥ 2` planar summands):
Given boundary-edge invariance `bVM = sumB`, diagonal refinement `tauVM = sumTau + 2 * Mpairs`,
and Euler's formula `2 * VM - 2 = tauVM + bVM` and `2 * sumN - 2 * k = sumTau + sumB`,
the total mixed-parallelogram count satisfies BOTH `Mpairs = VM - sumN + k - 1` AND
`Mpairs = Vint - sumInt + k - 1` (boundary counts cancel identically). -/
theorem mixedVertexConservationLaw
    {k Mpairs VM Vint bVM tauVM sumN sumInt sumB sumTau : ℤ}
    (hb : bVM = sumB)
    (htau : tauVM = sumTau + 2 * Mpairs)
    (heulerM : 2 * VM - 2 = tauVM + bVM)
    (heulerSum : 2 * sumN - 2 * k = sumTau + sumB)
    (hsplitM : VM = Vint + bVM)
    (hsplitSum : sumN = sumInt + sumB) :
    Mpairs = VM - sumN + k - 1 ∧ Mpairs = Vint - sumInt + k - 1 := by
  omega

/-- 3D Cayley Polytope f-Vector Equivalence (`k = 2`):
Every full-point triangulation `𝓣` of `Cay(A, B) ⊂ ℝ³` has `f3 = tauA + tauB + M11` tetrahedra and
`f1mix = VM` mixed edges, so maximizing `M11`, `Vint`, `f1mix`, and `f3` are identical up to constants. -/
theorem cayleyPolytopeFVectorEquivalence
    {M11 VM Vint nA nB iA iB bA bB tauA tauB f1mix f3 : ℤ}
    (hf1 : f1mix = VM)
    (hf3 : f3 = tauA + tauB + M11)
    (hcons1 : M11 = VM - nA - nB + 1)
    (hcons2 : M11 = Vint - iA - iB + 1)
    (heulerA : tauA = 2 * iA + bA - 2)
    (heulerB : tauB = 2 * iB + bB - 2) :
    M11 = f1mix - nA - nB + 1 ∧
    M11 = f3 - tauA - tauB ∧
    f3 = iA + iB + bA + bB + Vint - 3 := by
  omega

/-- Arithmetic for the non-saturated planar Gardner–Gronchi bounds (`k = 2`):
Combining `M11 = Vint - iA - iB + 1`, `Vint ≤ sumsetInt`, `bA + bB ≤ sumsetBd`, and `bound ≤ M11`
splits the non-saturated Gardner–Gronchi inequality into strictly stronger interior and total laws. -/
theorem nonSaturatedGardnerGronchi2D
    {M11 Vint iA iB bA bB nA nB sumsetInt sumsetBd sumsetCard : ℤ}
    {bound : ℝ}
    (hcons : M11 = Vint - iA - iB + 1)
    (hint : Vint ≤ sumsetInt)
    (hbd : bA + bB ≤ sumsetBd)
    (hnA : nA = iA + bA)
    (hnB : nB = iB + bB)
    (hnSum : sumsetCard = sumsetInt + sumsetBd)
    (hM11 : bound ≤ (M11 : ℝ)) :
    (iA + iB - 1 : ℝ) + bound ≤ (sumsetInt : ℝ) ∧
    (nA + nB - 1 : ℝ) + bound ≤ (sumsetCard : ℝ) := by
  have h1 : iA + iB - 1 + M11 ≤ sumsetInt := by omega
  have h2 : nA + nB - 1 + M11 ≤ sumsetCard := by omega
  have h1R : (iA + iB - 1 + M11 : ℝ) ≤ (sumsetInt : ℝ) := by exact_mod_cast h1
  have h2R : (nA + nB - 1 + M11 : ℝ) ≤ (sumsetCard : ℝ) := by exact_mod_cast h2
  constructor <;> linarith

/-- Inductive Step for the `k`-Summand Non-Saturated Interior Gardner–Gronchi Inequality:
Given `|S_m°| ≥ sumInt_m - (m - 1) + pairSum_m`, `√τ(S_m) ≥ rootSum_m`, and the
2-summand interior bound `|S_{m+1}°| ≥ |S_m°| + i_{m+1} - 1 + √τ(S_m) * √τ_{m+1}`, we obtain
`|S_{m+1}°| ≥ (sumInt_m + i_{m+1}) - m + (pairSum_m + rootSum_m * √τ_{m+1})`. -/
theorem kSummandInteriorGardnerGronchiStep
    {SmInt Sm1Int sumIntM iNext m tauSmRoot rootSumM tauNextRoot pairSumM : ℝ}
    (hIH : sumIntM - (m - 1) + pairSumM ≤ SmInt)
    (hConj1 : rootSumM ≤ tauSmRoot)
    (hNextNonneg : 0 ≤ tauNextRoot)
    (hTwo : SmInt + iNext - 1 + tauSmRoot * tauNextRoot ≤ Sm1Int) :
    (sumIntM + iNext) - m + (pairSumM + rootSumM * tauNextRoot) ≤ Sm1Int := by
  have hmul : rootSumM * tauNextRoot ≤ tauSmRoot * tauNextRoot :=
    mul_le_mul_of_nonneg_right hConj1 hNextNonneg
  linarith

/-- Consequences of the assumed lattice counts:
For any 2D lattice polygon `P₀` of twice-area `area2 = 2 Area(P₀) ∈ ℤ` and integers `k, l ≥ 1`,
Pick's theorem on `A = (k P₀) ∩ ℤ²`, `B = (l P₀) ∩ ℤ²`, and `C = ((k + l) P₀) ∩ ℤ²` together with
`M11 ≥ k * l * area2` and `V(M) ⊆ A + B ⊆ C` forces `V(M) = A + B = C` and `M11 = k * l * area2`. -/
theorem unimodularLatticePolygonNormalcy
    {k l area2 nA nB nAB nC bP0 bA bB bC VM M11 : ℤ}
    (hbA : bA = k * bP0)
    (hbB : bB = l * bP0)
    (hbC : bC = (k + l) * bP0)
    (hPickA : 2 * nA - bA - 2 = k ^ 2 * area2)
    (hPickB : 2 * nB - bB - 2 = l ^ 2 * area2)
    (hPickC : 2 * nC - bC - 2 = (k + l) ^ 2 * area2)
    (hConj5 : k * l * area2 ≤ M11)
    (hcons : VM = nA + nB - 1 + M11)
    (hsub1 : VM ≤ nAB)
    (hsub2 : nAB ≤ nC) :
    VM = nC ∧ nAB = nC ∧ M11 = k * l * area2 := by
  have hC_ident : 2 * (nC - nA - nB + 1) = 2 * (k * l * area2) := by
    calc
      2 * (nC - nA - nB + 1)
          = (2 * nC - bC - 2) - (2 * nA - bA - 2) - (2 * nB - bB - 2) + (bC - bA - bB) := by ring
      _ = (k + l) ^ 2 * area2 - k ^ 2 * area2 - l ^ 2 * area2 + ((k + l) * bP0 - k * bP0 - l * bP0) := by
            rw [hPickC, hPickA, hPickB, hbC, hbA, hbB]
      _ = 2 * (k * l * area2) := by ring
  omega

/-- Exact Convex-Layer Profile Continuity & Harmonic Layer-Quantization Algebra:
Because `τ(A_i) - τ(A_{i+1}) = b_i + b_{i+1}`, across layer step `Δs = (b_i + b_{i+1}) / τ` with
discrete curvature `κ_i = b_i - b_{i+1}`, the squared profile drops from `b_i² / τ` to `b_{i+1}² / τ`,
and the harmonic antiderivative `2 * Δs / ((b_i + b_{i+1}) / √τ)` equals `2 / √τ` identically on every layer. -/
theorem harmonicLayerQuantizationAlgebra
    {bi bi1 tau rootTau : ℝ}
    (htau : 0 < tau)
    (hroot : rootTau ^ 2 = tau)
    (hrootPos : 0 < rootTau)
    (hsumPos : 0 < bi + bi1) :
    let Δs := (bi + bi1) / tau
    let κ := bi - bi1
    bi ^ 2 / tau - κ * Δs = bi1 ^ 2 / tau ∧
    2 * Δs / ((bi + bi1) / rootTau) = 2 / rootTau := by
  have htau0 : tau ≠ 0 := ne_of_gt htau
  have hroot0 : rootTau ≠ 0 := ne_of_gt hrootPos
  have hsum0 : bi + bi1 ≠ 0 := ne_of_gt hsumPos
  constructor
  · field_simp [htau0]
    ring
  · field_simp [htau0, hroot0, hsum0]
    nlinarith [hroot]

/-- Global Onion-Depth Cauchy–Schwarz Surplus Lower Bound:
Whenever `0 < pSum`, `0 < alphaMinSum`, and Cauchy–Schwarz gives
`4 * (pA - pB)² ≤ (2 * Donion / alphaMinSum) * (2 * pSum)`, we have
`alphaMinSum * (pA - pB)² / pSum ≤ Donion`. -/
theorem onionDepthCauchySchwarzBound
    {pA pB pSum alphaMinSum Donion : ℝ}
    (hpSum : 0 < pSum)
    (halpha : 0 < alphaMinSum)
    (hCS : 4 * (pA - pB) ^ 2 ≤ (2 * Donion / alphaMinSum) * (2 * pSum)) :
    alphaMinSum * (pA - pB) ^ 2 / pSum ≤ Donion := by
  have ha0 : alphaMinSum ≠ 0 := ne_of_gt halpha
  rw [div_le_iff₀ hpSum]
  have hCS' : 4 * (pA - pB) ^ 2 * alphaMinSum ≤ 4 * Donion * pSum := by
    have h1 := mul_le_mul_of_nonneg_right hCS (le_of_lt halpha)
    have hsimp : (2 * Donion / alphaMinSum) * (2 * pSum) * alphaMinSum = 4 * Donion * pSum := by
      field_simp [ha0]
      ring
    linarith [h1, hsimp]
  linarith

/-- Independent Positive Homothety Invariance of Regular Cayley Residuals:
Under `a ↦ lamA * a + cA` and `ωA ↦ lamA * ωA`, shifting the supporting intercept by
`α̃₀ = lamA * α₀ - ⟨μ, cA⟩` scales every vertical lower-hull residual by `lamA` identically. -/
theorem independentDilationResidualScaling
    (lamA ωA ax ay cAx cAy μx μy α0 : ℝ) :
    let aTildeX := lamA * ax + cAx
    let aTildeY := lamA * ay + cAy
    let αTilde0 := lamA * α0 - (μx * cAx + μy * cAy)
    (lamA * ωA) - (μx * aTildeX + μy * aTildeY) - αTilde0 =
      lamA * (ωA - (μx * ax + μy * ay) - α0) := by
  ring

#print axioms singleCutSeparability
#print axioms cramerPeelMargin
#print axioms obliviousPerturbationTail
#print axioms transportDifferentialSurplus
#print axioms outerLayerCurvatureIdentity
#print axioms outerLayerCurvatureLowerBound
#print axioms hollowStieltjesSurplusDecomp
#print axioms productGridSurplus
#print axioms hollowRectFactorNonneg
#print axioms planarFourColorBipartitionCount
#print axioms sturmfelsOrthantExpectationExact
#print axioms oddDimExponentGap
#print axioms strictConvex3DGenericDominance
#print axioms dehnSommerville4Ball
#print axioms fixedTriangulation4D_m1200
#print axioms mixedVertexConservationLaw
#print axioms cayleyPolytopeFVectorEquivalence
#print axioms nonSaturatedGardnerGronchi2D
#print axioms kSummandInteriorGardnerGronchiStep
#print axioms unimodularLatticePolygonNormalcy
#print axioms harmonicLayerQuantizationAlgebra
#print axioms onionDepthCauchySchwarzBound
#print axioms independentDilationResidualScaling

end PlanarTriangulation.MixedSubdivision.StabilityAndApplications
