import LozengeBoard
import LozengeCoordinates
import Mathlib.Data.List.Nodup

/-! Coordinates and the sum over all roots of the matching-power series.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace Lozenge

theorem powerSums_down (n k j : ℕ) (hj : j ≤ k) :
    (powerSums n k)[j]! = ∑ v ∈ (down n).toFinset, (ratio n v [] k)[j]! := by
  rw [List.sum_toFinset _ (down_nodup n),powerSums,sum_fold_at _ _ (k+1) j (by omega)
    (fun a => ratio_length n a [] k) _ (by simp)]
  have hz : (List.replicate (k+1) (0:ℕ))[j]! = 0 := by
    rw [getElem!_pos _ _ (by simp; omega)]
    simp
  rw [hz,zero_add]

end Lozenge
