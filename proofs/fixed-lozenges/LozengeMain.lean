import LozengeTilings
import LozengeBoardSum
import LozengeBoardCoeff
import LozengeClippedSum
import LozengePartitionNewton

/-! Mathar's two conjectural fixed-lozenge formulas on the actual triangular board.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace Lozenge
open LozengeMatching PowerSeries Finset

/-- Evaluating the graph deletion quotient at each downward triangle gives
the positive power sums computed by the board sampler. -/
theorem actual_power {n : ℕ} (hn : 2 ≤ n) (k j : ℕ) (hj : j≤k) :
    (∑ v ∈ (down n).toFinset,
      coeff j (delRatio (removeLeft (boardEdges n) v) (boardEdges n))) =
        ((powerSums n k)[j]! : ℚ) := by
  rw [powerSums_down n k j hj, Nat.cast_sum]
  apply sum_congr rfl
  intro v hv
  have mem := List.mem_toFinset.mp hv
  have legal : ok n v [] := by
    refine ⟨Or.inr ?_, by simp⟩
    exact mem_down.mp mem
  rw [ratio_board_coeff hn k v [] legal j hj,boardRatio_down mem]

/-- For every side length from three onward, the numbers of actual matchings of
sizes five and six are the polynomials in Mathar's Conjectures 1 and 2. -/
theorem mathar_five_six {n : ℕ} (hn : 3 ≤ n) :
    (matchCount (boardEdges n) 5 : ℚ) = fivePoly.eval (n:ℚ) ∧
    (matchCount (boardEdges n) 6 : ℚ) = sixPoly.eval (n:ℚ) := by
  apply newton_formulas (n:ℚ) (fun i => (matchCount (boardEdges n) i : ℚ))
  refine ⟨by simp [matchCount_zero],?_⟩
  intro k
  have endpts : ∀ e ∈ boardEdges n, e.1∈(down n).toFinset := by
    rintro ⟨a,b⟩ he
    exact List.mem_toFinset.mpr (mem_boardEdges.mp he).1
  rw [partition_newton (down n).toFinset (boardEdges n) endpts k.val]
  apply sum_congr rfl
  intro i hi
  have ile : i<6 := by have := mem_range.mp hi; exact Nat.lt_of_lt_of_le this k.isLt
  rw [actual_power (by omega : 2≤n) 6 (i+1) (by omega),
    power_sums_through_six n hn (⟨i,ile⟩ : Fin 6)]


/-- Exact formulas for the cardinalities of tilings partitioning all unit
triangles into five or six adjacent lozenges and the remaining monomers. -/
theorem mathar_tilings {n : ℕ} (hn : 3 ≤ n) :
    (Nat.card (Tiling n 5) : ℚ) = fivePoly.eval (n:ℚ) ∧
    (Nat.card (Tiling n 6) : ℚ) = sixPoly.eval (n:ℚ) := by
  rw [tiling_count,tiling_count]
  exact mathar_five_six hn

end Lozenge
