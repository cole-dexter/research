import OffsetGraphOrder
import AbelianOffset

/-! Explicit parameters that separate unrestricted and abelian Cayley spectra.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular

/-- Degree 6j has doubled deficit 30j−16 at the chosen offset. -/
def fifthCount (j : ℕ) : ℕ := (6*j).choose 2 - (15*j-8)

private theorem twice_choose (r : ℕ) : 2*r.choose 2 = r*(r-1) := by
  rw [Nat.choose_two_right,mul_comm 2]
  exact Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self r)

theorem fifth_band {j : ℕ} (hj : 1≤j) : 2*((6*j).choose 2 - fifthCount j)+16 = 5*(6*j) := by
  have ord : 5≤6*j-1 := by omega
  have large := Nat.mul_le_mul_left (6*j) ord
  have b := twice_choose (6*j)
  unfold fifthCount
  omega

theorem dense_abelian_separation {j : ℕ} (large : 200≤j) :
    FirstOffset.Realized (6*j) (fifthCount j) ∧
    (AbelianRealizes (6*j) (fifthCount j) ↔ 3 ∣ j+1) := by
  have scale : 1200≤6*j := by omega
  have band := fifth_band (show 1≤j by omega)
  rw [offset_sixteen_graph_iff scale band,offset_sixteen_abelian_iff band scale]
  omega

theorem unbounded_nonabelian_required (N : ℕ) :
    ∃ r>N, ∃ c, FirstOffset.Realized r c ∧ ¬ AbelianRealizes r c := by
  let j := 3*(N+200)
  obtain ⟨graph,abelian⟩ := dense_abelian_separation (show 200≤j by dsimp [j]; omega)
  refine ⟨6*j,by dsimp [j]; omega,fifthCount j,graph,?_⟩
  rw [abelian]
  dsimp [j]; omega

#print axioms dense_abelian_separation
#print axioms unbounded_nonabelian_required
end TriangleRegular
