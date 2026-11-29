/- Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
import PacketWindows
import PalFastCheck

namespace PalindromeHamiltonian.Certificate.Data

noncomputable def passesFast (lo n : Nat) : Bool :=
  (List.range n).all fun j => fastRow rows edges (lo+j)

theorem good_of_fast {lo n : Nat} (h : passesFast lo n) : Good lo n := by
  simp only [passesFast,List.all_eq_true,List.mem_range] at h
  intro i h0 h1
  apply fastRow_ok
  have := h (i-lo) (by omega)
  simpa [Nat.add_sub_of_le h0] using this
end PalindromeHamiltonian.Certificate.Data
