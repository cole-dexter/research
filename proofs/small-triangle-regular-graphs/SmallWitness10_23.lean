import RowCertificate

/-! The 18-vertex witness for the (10,23) regular triangle-regular graph question of Hak,
Kozerenko, Lohvynov and Yarosh, arXiv:2602.23517v2, section 5.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular.Small
open Finset SimpleGraph

def rows10x23 (v : Fin 18) : ℕ := #[186210,146161,183672,47988,89294,237967,164767,250226,20205,93515,226069,209694,117915,249386,46997,94445,179888,77031][v.val]!

private theorem symmetric10x23 : ∀ u v : Fin 18, (rows10x23 u).testBit v.val = (rows10x23 v).testBit u.val := by decide +kernel
private theorem loopless10x23 : ∀ v : Fin 18, (rows10x23 v).testBit v.val = false := by decide +kernel

abbrev graph10x23 := encodedGraph rows10x23 symmetric10x23 loopless10x23

theorem graph10x23_parameters : IsTriangleRegular graph10x23 10 23 := by
  apply regular_of_rows
  · decide +kernel
  · decide +kernel

theorem graph10x23_connected : graph10x23.Connected := by
  apply connected_of_rows
  decide +kernel

#print axioms graph10x23_parameters
end TriangleRegular.Small
