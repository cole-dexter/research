import RowCertificate

/-! The 15-vertex witness for the (8,17) regular triangle-regular graph question of Hak,
Kozerenko, Lohvynov and Yarosh, arXiv:2602.23517v2, section 5.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular.Small
open Finset SimpleGraph

def rows15 (v : Fin 15) : ℕ := #[22448,15720,27352,28038,23237,14147,14902,27677,22059,20853,25003,12510,2931,3310,1949][v.val]!

private theorem symmetric15 : ∀ u v : Fin 15, (rows15 u).testBit v.val = (rows15 v).testBit u.val := by decide +kernel
private theorem loopless15 : ∀ v : Fin 15, (rows15 v).testBit v.val = false := by decide +kernel

abbrev graph15 := encodedGraph rows15 symmetric15 loopless15

theorem graph15_parameters : IsTriangleRegular graph15 8 17 := by
  apply regular_of_rows
  · decide +kernel
  · decide +kernel

theorem graph15_connected : graph15.Connected := by
  apply connected_of_rows
  decide +kernel

#print axioms graph15_parameters
end TriangleRegular.Small
