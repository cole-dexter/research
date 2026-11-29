import LozengeCount
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-! Local deletion-ratio coefficients through degree six in terms of barycentric thresholds.
Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/

namespace Lozenge
namespace Clipped

structure Term where
  a : ℕ
  b : ℕ
  c : ℕ
  coefficients : List ℕ

def terms : List Term := [
  ⟨0, 0, 0, [1, 3, 9, 27, 81, 243, 729]⟩,
  ⟨0, 0, 1, [0, 0, 2, 18, 114, 630, 3258]⟩,
  ⟨0, 0, 2, [0, 0, 0, 0, 4, 64, 656]⟩,
  ⟨0, 0, 3, [0, 0, 0, 0, 0, 0, 8]⟩,
  ⟨0, 1, 0, [0, 0, 2, 18, 114, 630, 3258]⟩,
  ⟨0, 1, 1, [0, 0, 0, 2, 36, 386, 3294]⟩,
  ⟨0, 1, 2, [0, 0, 0, 0, 0, 6, 148]⟩,
  ⟨0, 2, 0, [0, 0, 0, 0, 4, 64, 656]⟩,
  ⟨0, 2, 1, [0, 0, 0, 0, 0, 6, 148]⟩,
  ⟨0, 3, 0, [0, 0, 0, 0, 0, 0, 8]⟩,
  ⟨1, 0, 0, [0, 0, 2, 18, 114, 630, 3258]⟩,
  ⟨1, 0, 1, [0, 0, 0, 2, 36, 386, 3294]⟩,
  ⟨1, 0, 2, [0, 0, 0, 0, 0, 6, 148]⟩,
  ⟨1, 1, 0, [0, 0, 0, 2, 36, 386, 3294]⟩,
  ⟨1, 1, 1, [0, 0, 0, 0, 0, 24, 552]⟩,
  ⟨1, 2, 0, [0, 0, 0, 0, 0, 6, 148]⟩,
  ⟨2, 0, 0, [0, 0, 0, 0, 4, 64, 656]⟩,
  ⟨2, 0, 1, [0, 0, 0, 0, 0, 6, 148]⟩,
  ⟨2, 1, 0, [0, 0, 0, 0, 0, 6, 148]⟩,
  ⟨3, 0, 0, [0, 0, 0, 0, 0, 0, 8]⟩]

def evaluate (ts : List Term) (a b c h : ℕ) : ℕ :=
  (ts.map fun t => if t.a ≤ a ∧ t.b ≤ b ∧ t.c ≤ c then t.coefficients[h]! else 0).sum

theorem thresholds_le_three (t : Term) (ht : t ∈ terms) :
    t.a ≤ 3 ∧ t.b ≤ 3 ∧ t.c ≤ 3 := by
  have all : terms.all (fun t => t.a ≤ 3 && t.b ≤ 3 && t.c ≤ 3) := by decide
  have hv := List.all_eq_true.mp all t ht
  simpa [and_assoc] using hv

theorem evaluate_clip (a b c h : ℕ) :
    evaluate terms (min a 3) (min b 3) (min c 3) h = evaluate terms a b c h := by
  unfold evaluate
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨ha,hb,hc⟩ := thresholds_le_three t ht
  simp [ha, hb, hc]

/-- The full seven-entry deletion row at each of the 64 clipped coordinate triples. -/
theorem clipped_table (a b c : Fin 4) :
    ratio (a.val+b.val+c.val+2) (2*((a.val+b.val+c.val+2)*a.val+b.val)+1) [] 6 =
      List.ofFn (fun h : Fin 7 => evaluate terms a.val b.val c.val h.val) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide +kernel

end Clipped
end Lozenge
