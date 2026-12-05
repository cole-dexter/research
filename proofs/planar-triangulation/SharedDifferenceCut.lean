import Mathlib.Tactic

/-! Numeric transfer for a cut meeting at most half the other boundary in output sums.
The point-set alignment and its two cardinality estimates are mathematical inputs. -/
namespace PlanarTriangulation.SharedDifference


/-- Strict positivity from the two shifted budgets. Here s=b+p, t=b+2p. -/
theorem cut_strict {b p t s w x y z T : ℝ}
    (hb : 3 ≤ b) (hp : 3 ≤ p) (ht : t=b+2*p) (hs : s=b+p)
    (hint : 0 ≤ w*(w-1)) (hcut : 2*w ≤ b)
    (hbase : s ≤ y) (hz : z=x-y) (hz1 : 1 ≤ z) (hz2 : z ≤ 2*p)
    (budget : 2*t*T ≤ (2*t+x*(x-t))+(2*t+y*(y-t))+2*t*p) :
    4*t*T < (x+y+1-2*w)^2 := by
  have htx : 0 ≤ t+1-2*w := by linarith
  have hxy := mul_nonneg htx (show 0 ≤ x+y-2*s-z by linarith)
  have hsw := mul_nonneg (show 0 ≤ s by linarith) (show 0 ≤ b-2*w by linarith)
  have hzz := mul_nonneg (show 0 ≤ z-1 by linarith)
    (show 0 ≤ 2*(t+1-2*w)-z-1 by linarith)
  have hbp := mul_nonneg (show 0 ≤ p-1 by linarith) (show 0 ≤ b-3 by linarith)
  subst t
  subst s
  subst z
  nlinarith only [budget,hxy,hsw,hzz,hint,hbp,hp,hcut]

#print axioms cut_strict
end PlanarTriangulation.SharedDifference
