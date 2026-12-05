import Mathlib.Tactic

namespace PlanarTriangulation.TwoRowTerminal

/-- The outer endpoint can use two more effective rows than the interior.
The actual number of extra occupied rows is unrestricted. -/
theorem virtualOuter {n r w m v₀ v₁ b₀ T₀ : ℝ} (hn : 0 ≤ n) (hw : 1 ≤ w)
    (hr : n+2 ≤ r) (hmean : w*n+m ≤ v₁) (hrec : v₁+2*w+2 ≤ v₀)
    (hboundary : b₀ ≤ 2*v₀-2*w*r+2*r)
    (htri : T₀ = 2*(n+1)*(m+1)-2+b₀) :
    T₀ ≤ 2*(n+2)*(v₀-w*(n+2)) := by
  have reserve := mul_nonneg (show 0 ≤ n+1 by linarith)
    (show 0 ≤ v₀-(m+w*(n+2)+2) by nlinarith)
  have extra := mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hr)
  nlinarith

/-- Cross term between the two effective endpoint rectangles. -/
theorem mixed {n w m v₀ v₁ : ℝ} (hn : 0 ≤ n)
    (hmean : w*n+m ≤ v₁) (hrec : v₁+2*w+2 ≤ v₀) :
    2*(n+1)*(m+1)-2 ≤ (n+2)*(v₁-w*n)+n*(v₀-w*(n+2)) := by
  have extra₁ := mul_nonneg (show 0 ≤ n+2 by linarith) (sub_nonneg.mpr hmean)
  have extra₀ := mul_nonneg hn (show 0 ≤ (v₀-w*(n+2))-(m+2) by nlinarith)
  nlinarith

/-- A linear bound on each gain and three area-coefficient bounds imply
the interpolated triangulation inequality. -/
theorem interpolate {u f R n U V w T₀ T₁ k : ℝ} (hu : 0 ≤ u) (hf : 0 ≤ f)
    (hw : 0 ≤ w) (h₀ : T₀ ≤ 2*R*U) (h₁ : T₁ ≤ 2*n*V)
    (hm : k ≤ R*V+n*U) :
    2*w*(u^2*T₀+2*u*f*k+f^2*T₁) ≤ (u*(w*R+U)+f*(w*n+V))^2 := by
  have term₀ := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr h₀)
  have term₁ := mul_nonneg (sq_nonneg f) (sub_nonneg.mpr h₁)
  have crossing := mul_nonneg (mul_nonneg hu hf) (sub_nonneg.mpr hm)
  have area : 0 ≤ 2*(u*R+f*n)*(u*U+f*V)-(u^2*T₀+2*u*f*k+f^2*T₁) := by
    nlinarith
  have weighted := mul_nonneg hw area
  nlinarith [sq_nonneg (w*(u*R+f*n)-(u*U+f*V))]

/-- The exact triangular growth bound and one peel suffice at the cross coefficient. -/
theorem triangleMixed {v₀ v₁ I : ℝ} (hv : 0 ≤ v₁)
    (hg : 2*I ≤ (v₁+1)*(v₁+2)) (hr : v₁+3 ≤ v₀) :
    2*I-2 ≤ v₀*v₁ := by
  have extra := mul_nonneg hv (sub_nonneg.mpr hr)
  nlinarith

#print axioms virtualOuter
#print axioms mixed
#print axioms interpolate
#print axioms triangleMixed

end PlanarTriangulation.TwoRowTerminal
