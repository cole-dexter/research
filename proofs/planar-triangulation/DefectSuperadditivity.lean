import Mathlib.Tactic

namespace PlanarTriangulation.Multigraded

/-- For the eventual multigraded polynomial, the mixed-area inequality and
the affine defect leave its constant term plus the geometric mean of the two
defects as surplus over the squared triangulation target. -/
theorem affine_defect_surplus
    {vx vy vxy tx ty txy dx dy c : ℝ} (hx : 0≤tx) (hy : 0≤ty)
    (hdx : 0≤dx) (hdy : 0≤dy) (ex : vx=tx+dx) (ey : vy=ty+dy)
    (total : txy=vxy-dx-dy+c)
    (mixed : vx+vy+2*Real.sqrt vx*Real.sqrt vy≤vxy) :
    (Real.sqrt tx + Real.sqrt ty)^2 + c + 2*Real.sqrt dx*Real.sqrt dy ≤ txy := by
  have htx := Real.sq_sqrt hx
  have hty := Real.sq_sqrt hy
  have hdx' := Real.sq_sqrt hdx
  have hdy' := Real.sq_sqrt hdy
  have hvx := Real.sq_sqrt (show 0≤vx by linarith)
  have hvy := Real.sq_sqrt (show 0≤vy by linarith)
  have ident :
      (Real.sqrt vx * Real.sqrt vy)^2 -
        (Real.sqrt tx * Real.sqrt ty+Real.sqrt dx * Real.sqrt dy)^2 =
      (Real.sqrt tx * Real.sqrt dy - Real.sqrt dx * Real.sqrt ty)^2 := by
    rw [mul_pow, hvx, hvy, ex, ey, ←htx, ←hty, ←hdx', ←hdy']
    simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
    ring
  have gap : Real.sqrt tx * Real.sqrt ty+Real.sqrt dx * Real.sqrt dy ≤
      Real.sqrt vx * Real.sqrt vy := by
    have nonneg : 0≤Real.sqrt vx * Real.sqrt vy := by positivity
    nlinarith only [ident, sq_nonneg (Real.sqrt tx * Real.sqrt dy - Real.sqrt dx * Real.sqrt ty),
      nonneg, sq_nonneg (Real.sqrt vx * Real.sqrt vy -
        (Real.sqrt tx * Real.sqrt ty+Real.sqrt dx * Real.sqrt dy))]
  nlinarith only [gap, mixed, total, ex, ey, htx, hty]

#print axioms affine_defect_surplus
end PlanarTriangulation.Multigraded
