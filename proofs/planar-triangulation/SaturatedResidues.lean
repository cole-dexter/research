import Mathlib.Tactic

/-! Kernel check of the adjacent integer residues in the saturated
two-interior-point transfer. All theorem variables apart from the cardinality
range are unrestricted integers. -/
namespace PlanarTriangulation.Saturated

def rem (m z : ℤ) : ℤ := (z * (z - m) + 3 * m - 1) % (2 * m)

private theorem periodic (m z q : ℤ) : rem m (z + q * (2*m)) = rem m z := by
  unfold rem
  have h : (z+q*(2*m)) * (z+q*(2*m)-m)+3*m-1 =
      (z*(z-m)+3*m-1) + (q*(2*z+q*(2*m)-m))*(2*m) := by ring
  rw [h, Int.add_mul_emod_self_right]

private theorem small (m a : ℤ) (hm : 5 ≤ m) (hm' : m ≤ 10)
    (ha : 0 ≤ a) (ha' : a < 2*m) :
    m-1 ≤ rem m (a+m-1) + rem m a := by
  interval_cases m <;> interval_cases a <;> decide +kernel

/-- The inequality for every integer y, with the neighboring gain y+m−1. -/
theorem adjacent_residue_bound (m y : ℤ) (hm : 5 ≤ m) (hm' : m ≤ 10) :
    m-1 ≤ rem m (y+m-1) + rem m y := by
  let a := y % (2*m)
  let q := y / (2*m)
  have h : y = a + q * (2*m) := by
    dsimp [a,q]
    rw [mul_comm (y / (2*m)) (2*m), Int.emod_add_mul_ediv]
  have hw : y+m-1 = (a+m-1) + q * (2*m) := by omega
  rw [hw, periodic, h, periodic]
  exact small m a hm hm' (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))

/-- For the edge case x=y+m−1, the two exact floor bounds give the squared
triangulation inequality. The cardinality bounds are inputs to this lemma. -/
theorem adjacent_floor_transfer (m n i y : ℤ) (hm : 5 ≤ m) (hm' : m ≤ 10)
    (hn : n ≤ ((y+m-1)*((y+m-1)-m)+3*m-1)/(2*m))
    (hi : i ≤ (y*(y-m)+3*m-1)/(2*m)) :
    4*m*(n+i-2) ≤ ((y+m-1)+y-m)^2 := by
  have hx := Int.emod_add_mul_ediv ((y+m-1)*((y+m-1)-m)+3*m-1) (2*m)
  have hy := Int.emod_add_mul_ediv (y*(y-m)+3*m-1) (2*m)
  have hr := adjacent_residue_bound m y hm hm'
  unfold rem at hr
  have hp : 0 ≤ 2*m := by omega
  have h1 := mul_le_mul_of_nonneg_left hn hp
  have h2 := mul_le_mul_of_nonneg_left hi hp
  nlinarith only [hx, hy, hr, h1, h2]

#print axioms adjacent_residue_bound
#print axioms adjacent_floor_transfer
end PlanarTriangulation.Saturated
