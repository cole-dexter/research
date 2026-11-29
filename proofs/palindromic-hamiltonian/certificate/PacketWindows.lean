/- Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
import Packed
import CertSound

namespace PalindromeHamiltonian.Certificate.Data

noncomputable def passesWindow (lo n : Nat) : Bool :=
  (List.range n).all fun j => checkRow rows edges (lo+j)

def Good (lo n : Nat) : Prop := ∀ i, lo ≤ i → i < lo+n → checkRow rows edges i

theorem good_of_pass {lo n : Nat} (h : passesWindow lo n) : Good lo n := by
  simp only [passesWindow,List.all_eq_true,List.mem_range] at h
  intro i h0 h1
  have := h (i-lo) (by omega)
  simpa [Nat.add_sub_of_le h0] using this

theorem joinWindows {lo a b : Nat} (l : Good lo a) (r : Good (lo+a) b) : Good lo (a+b) := by
  intro i lb ub
  by_cases ch : i < lo+a
  · exact l i lb ch
  · exact r i (by omega) (by omega)

theorem all_values (h : Good 0 rowCount) : ∀ i < rowCount, (rows i).val = value (rows i) := by
  exact checked_row_values rowCount rows edges (fun i hi => h i (Nat.zero_le _) (by simpa using hi))

end PalindromeHamiltonian.Certificate.Data
