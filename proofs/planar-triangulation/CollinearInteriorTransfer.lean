import Mathlib.Tactic

namespace PlanarTriangulation.CollinearInteriorTransfer

/-- Scott's cap absorbs the possible negative constant after completing
the square in the capped single-layer branch. -/
theorem absorb_scott {b p t L : ℝ} (tdef : t=b+2*p) (cap : t≤L)
    (scott : 2*b-8≤L) : 0≤(2*p-b+8)/8+L-t := by
  by_cases pos : b≤2*p+8 <;> linarith

/-- A single interior layer and gain at least four times the interior-site
excess imply the strong triangulation bound. -/
theorem four_row_transfer {b p t h i n y L : ℝ} (ht : 0<t) (hp : 0≤p)
    (tdef : t=b+2*p) (hdef : h=t-p-2) (cap : t≤L) (scott : 2*b-8≤L)
    (single : i≤y-L ∨ i≤(y-h)/2) (gain : n+4*p ≤ i + y) :
    t*(n+i-2) ≤ (y-p)^2 := by
  have rem := absorb_scott tdef cap scott
  have reserve := mul_nonneg ht.le rem
  have gc := mul_nonneg ht.le (sub_nonneg.mpr gain)
  rcases single with high | low
  · have one := mul_nonneg ht.le (show 0≤y-L-i by linarith)
    rw [show b=t-2*p by linarith] at reserve
    nlinarith [sq_nonneg (y-p-3*t/2)]
  · have two := mul_nonneg ht.le (show 0≤y-h-2*i by linarith)
    rw [hdef] at two
    nlinarith [sq_nonneg (y-p-t), mul_nonneg ht.le hp]

end PlanarTriangulation.CollinearInteriorTransfer
