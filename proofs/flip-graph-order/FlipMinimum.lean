import FlipPacking
import FlipConstruction
import FlipSlack
import FlipConvention
import FlipEquality

/-! Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/

/-! The finite nonempty realizations used in the minimum-order question. -/
namespace FlipGraph

def realizationOrders (b r : ℕ) : Set ℕ :=
  {n | ∃ (V : Type) (f : Fintype V) (_ : Nonempty V) (g : Coloring V),
    @IsFlip V f g b r ∧ @Fintype.card V f = n}

theorem realization_upper {b r : ℕ} (hb : 1 ≤ b) (h : 2*(r+1) ≤ b*(b+1)) :
    (b+1)*(r+1) ∈ realizationOrders b r := by
  let V := Cyclic.Vertex b r
  exact ⟨V,inferInstance,inferInstance,Cyclic.graph b r,
    Cyclic.isFlip hb (by simpa [Nat.mul_comm] using h),
    (Cyclic.order b r).trans (Nat.mul_comm _ _)⟩

/-- At the largest admissible red degree the minimum order is (b+1)(r+1). -/
theorem endpoint_minimum {b r : ℕ} (hb : 3 ≤ b) (edge : 2*(r+1) = b*(b+1)) :
    IsLeast (realizationOrders b r) ((b+1)*(r+1)) := by
  refine ⟨realization_upper (by omega) edge.le,?_⟩
  rintro n ⟨V,f,ne,g,h,rfl⟩
  let := f
  let := ne
  have hmul := Nat.mul_le_mul_right (b+1) hb
  exact packing_lower h hb (by omega) (rigid_of_endpoint h edge)

/-- The source's binomial form of the endpoint formula. -/
theorem endpoint_minimum_choose (b : ℕ) (hb : 3 ≤ b) :
    IsLeast (realizationOrders b ((b+1).choose 2 - 1)) ((b+1)*(b+1).choose 2) := by
  have cross : 2*((b+1).choose 2) = b*(b+1) := by
    have h : (b+1)*b = (b+1).choose 2 * 2 := by
      simpa using Nat.add_one_mul_choose_eq b 1
    simpa only [Nat.mul_comm] using h.symm
  have pos : 0 < (b+1).choose 2 := Nat.choose_pos (by omega)
  have z : (b+1).choose 2 - 1 + 1 = (b+1).choose 2 := by omega
  simpa only [z] using endpoint_minimum (r:=(b+1).choose 2-1) hb (by rwa [z])

end FlipGraph
