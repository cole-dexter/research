import LozengeBoardSeries
import LozengeRatioSeries

/-! Correctness of the sampler for the triangular board's genuine matching polynomial.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace Lozenge
open PowerSeries LozengeMatching

theorem ratio_board_coeff {n : ℕ} (hn : 2≤n) (d v : ℕ) (D : List ℕ) (h : ok n v D)
    (i : ℕ) (hi : i≤d) :
    ((ratio n v D d)[i]! : ℚ) = coeff i (boardRatio n v D) :=
  ratio_series_spec n (boardRatio n) (ok n) (fun _ _ h _ hw => next_ok h hw)
    (boardRatio_step n hn) d v D h i hi

theorem boardRatio_down {n v : ℕ} (hv : v∈down n) :
    boardRatio n v [] = delRatio (removeLeft (boardEdges n) v) (boardEdges n) := by
  have hp : v%2=1 := by
    obtain ⟨a,b,_,rfl⟩ := mem_down.mp hv
    simp [downCode,upCode]
  have empty : liveEdges n [] = boardEdges n := by ext; simp [liveEdges]
  rw [boardRatio,live_left n v [] hp,empty]

#print axioms ratio_board_coeff
#print axioms boardRatio_down
end Lozenge
