import Mathlib.Tactic

/-! Quadratic transform in the planar three-projection bound. The weighted
sum is the mixed area in primitive lattice coordinates. Geometry supplies
the projected level counts and the three positive segment lengths. -/
namespace PlanarTriangulation.HexagonTransform

private def area (x y z : ℝ) := x*y+x*z+y*z

private def mixed (h k l x y z : ℝ) :=
  h*(y+z)+k*(x+z)+l*(x+y)

/-- In triangle coordinates a=y+z, b=x+z, c=x+y the continuous
projection envelope is the area of the zonotope with lengths x,y,z. -/
theorem triangle_envelope (x y z : ℝ) :
    (y+z)*(x+z)-((y+z)+(x+z)-(x+y))^2/4 = x*y+x*z+y*z := by ring

private theorem defect_identity (h k l x y z : ℝ) :
    (h^2+k^2+l^2)*(mixed h k l x y z ^ 2 - 4*area h k l*area x y z) =
      ((x+y+z)*(h^2+k^2+l^2)-(h+k+l)*(h*x+k*y+l*z))^2+
      (2*area h k l)*((h*y-k*x)^2+(h*z-l*x)^2+(k*z-l*y)^2) := by
  unfold area mixed
  ring

private theorem zero_minors (a b c : ℝ) (h : a^2+b^2+c^2=0) : a=0 ∧ b=0 ∧ c=0 := by
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [h,sq_nonneg a,sq_nonneg b,sq_nonneg c]

/-- A sum-of-squares certificate for the triangle regime. Equality requires
all three minors of the two rows of segment lengths to vanish. -/
theorem weighted_triangle {h k l : ℝ} (hh : 0<h) (hk : 0<k) (hl : 0<l)
    (x y z : ℝ) :
    4*(h*k+h*l+k*l)*(x*y+x*z+y*z) ≤ (h*(y+z)+k*(x+z)+l*(x+y))^2 ∧
    ((h*(y+z)+k*(x+z)+l*(x+y))^2 = 4*(h*k+h*l+k*l)*(x*y+x*z+y*z) →
      h*y=k*x ∧ h*z=l*x ∧ k*z=l*y) := by
  have coef : 0<2*area h k l := by unfold area; positivity
  have normpos : 0<h^2+k^2+l^2 := by positivity
  have minors : 0 ≤ (h*y-k*x)^2+(h*z-l*x)^2+(k*z-l*y)^2 := by positivity
  have term : 0≤(2*area h k l)*((h*y-k*x)^2+(h*z-l*x)^2+(k*z-l*y)^2) := by positivity
  have ident := defect_identity h k l x y z
  have hpos : 0≤(h^2+k^2+l^2)*(mixed h k l x y z ^ 2 - 4*area h k l*area x y z) := by
    rw [ident]
    positivity
  have hdiff := nonneg_of_mul_nonneg_right hpos normpos
  constructor
  · exact sub_nonneg.mp hdiff
  · intro equality
    change mixed h k l x y z ^ 2 = 4*area h k l*area x y z at equality
    rw [equality, sub_self, mul_zero] at ident
    have zero : (2*area h k l)*((h*y-k*x)^2+(h*z-l*x)^2+(k*z-l*y)^2)=0 := by
      linarith [sq_nonneg ((x+y+z)*(h^2+k^2+l^2)-(h+k+l)*(h*x+k*y+l*z))]
    have mz := (mul_eq_zero.mp zero).resolve_left (ne_of_gt coef)
    obtain ⟨e₁,e₂,e₃⟩ := zero_minors _ _ _ mz
    exact ⟨sub_eq_zero.mp e₁,sub_eq_zero.mp e₂,sub_eq_zero.mp e₃⟩

/-- If c dominates a+b, the projection envelope ab makes the weighted bound
strict for a hexagon with three nonzero generator lengths. -/
theorem weighted_dominant {h k l a b c : ℝ} (hh : 0<h) (hk : 0<k) (hl : 0<l)
    (ha : 0<a) (hb : 0<b) (dom : a+b≤c) :
    4*(h*k+h*l+k*l)*a*b < (h*a+k*b+l*c)^2 := by
  have basepos : 0<(h+l)*a+(k+l)*b := by positivity
  have gains := mul_le_mul_of_nonneg_left dom hl.le
  have increase : ((h+l)*a+(k+l)*b)^2≤(h*a+k*b+l*c)^2 := by
    apply sq_le_sq' <;> nlinarith
  have strict : 0<4*l^2*a*b := by positivity
  nlinarith only [strict, increase, sq_nonneg ((h+l)*a-(k+l)*b)]

#print axioms triangle_envelope
#print axioms weighted_triangle
#print axioms weighted_dominant
end PlanarTriangulation.HexagonTransform
