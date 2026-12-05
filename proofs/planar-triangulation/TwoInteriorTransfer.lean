import Mathlib.Tactic

/-! Cleared-denominator form of the interior-companion transfer.
The cardinality inequalities, including the endpoint exception, are inputs. -/
namespace PlanarTriangulation.TwoInterior

/-- This is `2*m*F(g)` for the real envelope `F(g) = 1 + g*(g-m)/(2*m)`. -/
def numerator (m g : ℤ) : ℤ := 2*m + g*(g-m)

/-- Both cardinality estimates may lose at most `(m-1)/(2*m)`. At the single
integer boundary `x-y=m-1`, one of the two estimates holds without the loss. -/
theorem squared_transfer (m n i x y : ℤ) (hm : 5 ≤ m) (hin : i ≤ n)
    (hx : m-1 ≤ x) (_hy : m-1 ≤ y) (hshifts : n ≤ i+y-2)
    (hn : 2*m*n ≤ numerator m x + (m-1))
    (hi : 2*m*i ≤ numerator m y + (m-1))
    (hedge : x-y=m-1 → 2*m*n ≤ numerator m x ∨ 2*m*i ≤ numerator m y) :
    4*m*(n+i-2) ≤ (x+y-m)^2 := by
  have hm0 : 0 ≤ m := by omega
  unfold numerator at hn hi hedge
  by_cases hxy : x ≤ y
  · have hni := mul_nonneg hm0 (sub_nonneg.mpr hin)
    have hclip := mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 3*x+y-2*m by omega)
    nlinarith only [hn, hni, hclip, sq_nonneg (m-2)]
  by_cases hfar : y+m ≤ x
  · have hg := mul_nonneg hm0 (show 0 ≤ i+y-2-n by omega)
    have hclip := mul_nonneg (show 0 ≤ x-y-m by omega) (show 0 ≤ x+3*y-m by omega)
    nlinarith only [hi, hg, hclip, hm0]
  by_cases hmid : x-y ≤ m-2
  · have hslack := mul_nonneg (show 0 ≤ m-2-(x-y) by omega)
        (show 0 ≤ m-2+(x-y) by omega)
    nlinarith only [hn, hi, hslack]
  have he : x-y = m-1 := by omega
  have hesq : (x-y)^2 = (m-1)^2 := by rw [he]
  rcases hedge he with H | H
  · nlinarith only [H, hi, hesq]
  · nlinarith only [H, hn, hesq]

/-- Square-root conclusion for a nonnegative companion triangulation count. -/
theorem sqrt_transfer (m n i x y : ℤ) (hm : 5 ≤ m) (hbase : 0 ≤ n+i-2)
    (hin : i ≤ n) (hx : m-1 ≤ x) (hy : m-1 ≤ y) (hshifts : n ≤ i+y-2)
    (hn : 2*m*n ≤ numerator m x + (m-1))
    (hi : 2*m*i ≤ numerator m y + (m-1))
    (hedge : x-y=m-1 → 2*m*n ≤ numerator m x ∨ 2*m*i ≤ numerator m y) :
    Real.sqrt ((n:ℝ)+i-2) + Real.sqrt (m:ℝ) ≤ Real.sqrt ((n:ℝ)+i-2+x+y) := by
  have hs := squared_transfer m n i x y hm hin hx hy hshifts hn hi hedge
  have hs' : 4*(m:ℝ)*((n:ℝ)+i-2) ≤ ((x:ℝ)+y-m)^2 := by exact_mod_cast hs
  have hm' : (0:ℝ) ≤ m := by exact_mod_cast (show (0:ℤ) ≤ m by omega)
  have hb' : 0 ≤ (n:ℝ)+i-2 := by exact_mod_cast hbase
  have hp' : 0 ≤ (x:ℝ)+y-m := by exact_mod_cast (show 0 ≤ x+y-m by omega)
  have hprod : (2 * Real.sqrt ((n:ℝ)+i-2) * Real.sqrt (m:ℝ))^2 =
      4*(m:ℝ)*((n:ℝ)+i-2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hb', Real.sq_sqrt hm']
    ring
  have hcross : 2 * Real.sqrt ((n:ℝ)+i-2) * Real.sqrt (m:ℝ) ≤ (x:ℝ)+y-m := by
    apply (sq_le_sq₀ (by positivity) hp').1
    rwa [hprod]
  apply Real.le_sqrt_of_sq_le
  nlinarith only [hcross, Real.sq_sqrt hb', Real.sq_sqrt hm']

#print axioms squared_transfer
#print axioms sqrt_transfer
end PlanarTriangulation.TwoInterior
