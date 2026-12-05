import Mathlib

/-! Scalar steps in the lattice triangle theorem. The geometric localization and
the combinatorial bounds on holes in individual residues are written proofs. -/
namespace PlanarTriangulation.CommonRays

/-- Multiplying the upper bounds on two integer ceiling numerators costs at most
the rectangle area times the deficit. -/
theorem numerator_bound (a b k : ℝ) (hk : 1 ≤ k)
    (ht : k ≤ (a - 1) * (b - 1)) :
    (k + b - 1) * (k + a - 1) ≤ a * b * k := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr ht)]

/-- The integer ceiling-product estimate for positive integral intercepts. -/
theorem ceiling_product (a b k : ℕ) (ha : 0 < a) (hb : 0 < b) (hk : 1 ≤ k)
    (hcap : (k : ℝ) ≤ (a - 1 : ℝ) * (b - 1 : ℝ)) :
    ((k + b - 1) / b) * ((k + a - 1) / a) ≤ k := by
  have h1 := Nat.div_mul_le_self (k + b - 1) b
  have h2 := Nat.div_mul_le_self (k + a - 1) a
  have h3 := Nat.mul_le_mul h1 h2
  have hnb : 1 ≤ k + b := by omega
  have hna : 1 ≤ k + a := by omega
  have num : (k + b - 1) * (k + a - 1) ≤ a * b * k := by
    exact_mod_cast (show ((k + b - 1 : ℕ) : ℝ) * ((k + a - 1 : ℕ) : ℝ) ≤
        (a : ℝ) * (b : ℝ) * (k : ℝ) by
      simpa only [Nat.cast_sub hnb, Nat.cast_sub hna, Nat.cast_add, Nat.cast_one] using
        numerator_bound a b k (by exact_mod_cast hk) hcap)
  have le := h3.trans num
  have hc : (((k + b - 1) / b) * ((k + a - 1) / a)) * (a * b) ≤ k * (a * b) := by
    simpa only [mul_comm, mul_assoc, mul_left_comm] using le
  exact Nat.le_of_mul_le_mul_right hc (Nat.mul_pos ha hb)

/-- Converting the count of missing sites into the summed-intercept area bound. -/
theorem triangle_count (a b c d index holes tau : ℝ)
    (hcount : tau = index * (a*b + c*d + 2*b*c) - 2*holes)
    (hholes : 2*holes ≤ index * (b*c - a*d)) :
    index * (a+c) * (b+d) ≤ tau := by
  nlinarith only [hcount, hholes]

#print axioms numerator_bound
#print axioms ceiling_product
#print axioms triangle_count
end PlanarTriangulation.CommonRays
