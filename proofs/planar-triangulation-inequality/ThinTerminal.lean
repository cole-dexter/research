import Mathlib.Tactic

/-!
Arithmetic for the terminal layer of a thin planar summand. The inputs
concerning physical sets are the single-switch path estimates, the boundary
count on the two extreme rows, and the exact one-layer decrease.
-/
namespace PlanarTriangulation.ThinTerminal

/-- Capacity of a terminal triangular profile from all individual row bounds. -/
theorem triangular_rows (k : ℕ) (row : ℕ → ℝ) (z : ℝ)
    (hwidth : (k : ℝ) ≤ z)
    (hrow : ∀ j : ℕ, j ≤ k → row j ≤ 1 + z - j) :
    2 * ∑ j ∈ Finset.range (k+1), row j ≤ (z+1)*(z+2) := by
  have aux (n : ℕ) (hn : n ≤ k) :
      2 * ∑ j ∈ Finset.range (n+1), row j ≤ (n+1 : ℝ)*(2+2*z-n) := by
    induction n with
    | zero => simpa using (show 2*row 0 ≤ 2+2*z by linarith [hrow 0 (by omega)])
    | succ n ih =>
      have old := ih (by omega)
      have next := hrow (n+1) hn
      rw [Finset.sum_range_succ]
      push_cast at *
      nlinarith only [old, next]
  have hp := mul_nonneg (sub_nonneg.mpr hwidth)
    (show 0 ≤ z-k+1 by linarith)
  nlinarith only [aux k le_rfl, hp]

/-- A product bound at the cross coefficient, together with the two endpoint
bounds, gives the complete weighted edge, including both endpoint weights. -/
theorem from_product (s I T₀ T₁ v₀ v₁ l u : ℝ)
    (hl : 0 ≤ l) (hu : 0 ≤ u)
    (h₀ : s*T₀ ≤ v₀^2) (h₁ : s*T₁ ≤ v₁^2)
    (hc : s*(2*I-2) ≤ v₀*v₁) :
    s*(l^2*T₀ + 2*l*u*(2*I-2) + u^2*T₁) ≤ (l*v₀+u*v₁)^2 := by
  nlinarith only [mul_nonneg (sq_nonneg l) (sub_nonneg.mpr h₀),
    mul_nonneg (sq_nonneg u) (sub_nonneg.mpr h₁),
    mul_nonneg (mul_nonneg hl hu) (sub_nonneg.mpr hc)]

/-- The same row-count formula applies to a triangle, the full doubled
unimodular triangle, and its version with one missing side midpoint. -/
theorem triangular_product (z v₀ v₁ I : ℝ) (hz : 0 ≤ z)
    (hmass : 2*I ≤ (z+1)*(z+2)) :
    (v₁ = z → v₁+3 ≤ v₀ → 2*I-2 ≤ v₀*v₁) ∧
    (v₁ = 2*z → v₁+5 ≤ v₀ → 3*(2*I-2) ≤ v₀*v₁) ∧
    (v₁ = 2*z → v₁+6 ≤ v₀ → 4*(2*I-2) ≤ v₀*v₁) := by
  constructor
  · rintro rfl h
    nlinarith only [hmass, mul_nonneg hz (sub_nonneg.mpr h)]
  constructor
  · rintro rfl h
    nlinarith only [hmass, hz, sq_nonneg z, mul_nonneg hz (sub_nonneg.mpr h)]
  · rintro rfl h
    nlinarith only [hmass, mul_nonneg hz (sub_nonneg.mpr h)]

/-- For a two-row summand with at least four sites, combine the true inner
number of gaps with a virtual outer number exactly two larger. All variables
are real, so using natural row counts needs only their numerical bounds. -/
theorem virtual_rows (n r w W₀ W₁ I v₀ v₁ T₀ T₁ b l u : ℝ)
    (hn : 0 ≤ n) (hw : 1 ≤ w) (hr : n+2 ≤ r)
    (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hv₀ : v₀ = w*(n+2)+W₀) (hv₁ : v₁ = w*n+W₁)
    (hrecur : v₁+2*w+2 ≤ v₀)
    (havg : I ≤ (n+1)*(W₁+1))
    (hboundary : b ≤ 2*v₀-2*w*r+2*r)
    (hcount : T₀ = 2*I+b-2) (hinner : T₁ ≤ 2*n*W₁) :
    2*w*(l^2*T₀+2*l*u*(2*I-2)+u^2*T₁) ≤ (l*v₀+u*v₁)^2 := by
  have hdiff : W₁+2 ≤ W₀ := by linarith
  have hp := mul_nonneg (show 0 ≤ w-1 by linarith) (show 0 ≤ r-(n+2) by linarith)
  have hq := mul_nonneg (show 0 ≤ n+1 by linarith) (sub_nonneg.mpr hdiff)
  have hb : T₀ ≤ 2*(n+2)*W₀ := by
    rw [hv₀] at hboundary
    nlinarith only [hboundary,hcount,hp,hq,havg]
  have hc : 2*I-2 ≤ (n+2)*W₁ + n*W₀ := by
    nlinarith only [havg,mul_nonneg hn (sub_nonneg.mpr hdiff)]
  let R := l*(n+2)+u*n
  let W := l*W₀+u*W₁
  have hm : l^2*T₀+2*l*u*(2*I-2)+u^2*T₁ ≤ 2*R*W := by
    dsimp [R,W]
    nlinarith only [mul_nonneg (sq_nonneg l) (sub_nonneg.mpr hb),
      mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hinner),
      mul_nonneg (mul_nonneg hl hu) (sub_nonneg.mpr hc)]
  have hnonneg : 0 ≤ 2*w := by linarith
  have hid : l*v₀+u*v₁ = w*R+W := by rw [hv₀,hv₁]; dsimp [R,W]; ring
  rw [hid]
  nlinarith only [mul_le_mul_of_nonneg_left hm hnonneg, sq_nonneg (w*R-W)]

#print axioms triangular_rows
#print axioms from_product
#print axioms triangular_product
#print axioms virtual_rows
end PlanarTriangulation.ThinTerminal
