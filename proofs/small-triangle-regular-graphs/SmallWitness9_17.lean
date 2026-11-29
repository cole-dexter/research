import RowCertificate

/-! The 18-vertex witness for the (9,17) regular triangle-regular graph question of Hak,
Kozerenko, Lohvynov and Yarosh, arXiv:2602.23517v2, section 5.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular.Small
open Finset SimpleGraph

def rows9x17 (v : Fin 18) : ℕ := #[42358,233593,155281,170946,84775,181139,206219,23404,114937,40124,127557,221852,206478,252993,44468,26411,146770,79982][v.val]!

private theorem symmetric9x17 : ∀ u v : Fin 18, (rows9x17 u).testBit v.val = (rows9x17 v).testBit u.val := by decide +kernel
private theorem loopless9x17 : ∀ v : Fin 18, (rows9x17 v).testBit v.val = false := by decide +kernel

abbrev graph9x17 := encodedGraph rows9x17 symmetric9x17 loopless9x17

theorem graph9x17_parameters : IsTriangleRegular graph9x17 9 17 := by
  apply regular_of_rows
  · decide +kernel
  · decide +kernel

theorem graph9x17_connected : graph9x17.Connected := by
  apply connected_of_rows
  decide +kernel

#print axioms graph9x17_parameters
end TriangleRegular.Small
