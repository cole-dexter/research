import FlipOverlap
import FlipConvention

/-!
# The center omitted by the blue stars of red neighbors

Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

The closed blue star of a red neighbor of `v` cannot contain `v` itself.
Removing this diagonal term strengthens the integer-moment bound for all
parameters and rules out every order below fourteen for a (3,4)-flip graph.
-/

namespace FlipGraph
open Finset
variable {V : Type*} [Fintype V] (g : Coloring V)

/-- The integer-moment estimate with its diagonal term removed.  For `j=1`
this is the two-term inclusion-exclusion bound with only `|V|−1` possible
vertices in the union. -/
theorem center_omitted_moment [Nonempty V] {b r : ℕ} (h : IsFlip g b r)
    (hbr : b<r) (j : ℕ) :
    2*j*r*(b+1) + j*(j+1) ≤ j*(j+1)*Fintype.card V + r*(b*(b+1)-2*(r+1)) := by
  classical
  have elementary (z : ℕ) : (2*j+1)*z ≤ z^2+j*(j+1) := by
    by_cases hz : z≤j
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hz
      rw [hd]; nlinarith
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show j+1≤z by omega)
      rw [hd]; nlinarith
  have row (v w : V) : (2*j+1)*coverMultiplicity g v w + (if w=v then j*(j+1) else 0) ≤
      (coverMultiplicity g v w)^2+j*(j+1) := by
    by_cases hw : w=v
    · subst w; simp [coverMultiplicity_self]
    · simpa [hw] using elementary (coverMultiplicity g v w)
  have summed := sum_le_sum (s:=univ) (fun v _ => sum_le_sum (s:=univ) (fun w _ => row v w))
  simp_rw [sum_add_distrib,← mul_sum,totalMultiplicity g h] at summed
  simp only [sum_ite_eq',mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul] at summed
  have high := energy_upper g h hbr
  have slack := Nat.mul_le_mul_left r (badWedge_bound h)
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card V) _ Fintype.card_pos
  nlinarith only [summed,high,slack]

/-- The blue handshaking identity as a divisibility statement. -/
theorem even_blue_degree_sum {b r : ℕ} (h : IsFlip g b r) :
    ∃ m : ℕ, Fintype.card V * b = 2*m := by
  classical
  obtain ⟨m,hm⟩ := orderedEdges_even g.blue g.blue_symm g.blue_irrefl (univ : Finset V)
  refine ⟨m,?_⟩
  have hsum : orderedEdges g.blue (univ : Finset V) = ∑ _v : V, b := by
    unfold orderedEdges
    apply sum_congr rfl
    intro v _
    exact h.blue_degree v
  simpa [hsum] using hm

/-- Thirteen follows from the omitted center, and the blue degree three
forces even order. -/
theorem order_at_least_fourteen [Nonempty V] (h : IsFlip g 3 4) : 14 ≤ Fintype.card V := by
  have h13 := center_omitted_moment g h (by decide) 1
  obtain ⟨m,hm⟩ := even_blue_degree_sum g h
  omega

end FlipGraph
