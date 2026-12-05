import Std

namespace PlanarEhrhart

/-- The denominator-cleared identity given the polygon's count and first difference.
    All variables are integers, so a negative correction is represented faithfully. -/
theorem correction (h b k n g : Int)
    (hn : 2 * n = h * k ^ 2 + b * k + 2)
    (hg : 2 * g = 2 * h * k + h + b) :
    4 * h * (2 * n - 2) =
      (2 * g) * (2 * g - 2 * h) + h ^ 2 - b ^ 2 := by
  rw [hn, hg]
  grind

/-- Difference of consecutive Ehrhart counts. -/
theorem difference (h b k n next : Int)
    (hn : 2 * n = h * k ^ 2 + b * k + 2)
    (hnext : 2 * next = h * (k+1) ^ 2 + b * (k+1) + 2) :
    2 * (next - n) = 2 * h * k + h + b := by
  calc
    2 * (next - n) = 2 * next - 2 * n := by grind
    _ = 2 * h * k + h + b := by rw [hn, hnext]; grind

/-- The cross term in the triangle counts of three consecutive homothetic sets. -/
theorem triangle_cross_term (h k : Int) :
    h * (k+1) ^ 2 - h * k ^ 2 - h = 2 * h * k := by
  grind

/-- With area indexed by h=5 and three boundary sites, the count is 2/5
    above the candidate F_5; this equivalent equation uses integers only. -/
theorem det_five_difference (k n g : Int)
    (hn : 2 * n = 5 * k ^ 2 + 3 * k + 2)
    (hg : 2 * g = 2 * 5 * k + 5 + 3) :
    10 * (n - 1) = g * (g - 5) + 4 := by
  have := correction 5 3 k n g hn hg
  grind

#print axioms correction
#print axioms difference
#print axioms triangle_cross_term
#print axioms det_five_difference

end PlanarEhrhart
