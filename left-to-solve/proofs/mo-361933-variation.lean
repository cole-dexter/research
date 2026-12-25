import Mathlib

/-!
# Variation bound for a polygon in the unit ball

Cole Dexter (@cole-dexter) and GPT-6 via Codex.
-/

namespace OMA.S_mo_361933

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The choice of vector may vary from edge to edge. Only the projection in
the direction of that edge enters the hypothesis. The permutation can be the
successor map of any finite parametrized closed polygon. -/
theorem length_le_variation {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (x F : ι → E)
    (hx : ∀ i, ‖x i‖ ≤ 1)
    (hF : ∀ i, ‖x (σ i) - x i‖ ≤ ⟪F i, x (σ i) - x i⟫) :
    ∑ i, ‖x (σ i) - x i‖ ≤ ∑ i, ‖F i - F (σ i)‖ := by
  have shift := Equiv.sum_comp σ (fun i => ⟪F i, x i⟫)
  calc
    _ ≤ ∑ i, ⟪F i, x (σ i) - x i⟫ := sum_le_sum fun i _ => hF i
    _ = ∑ i, ⟪F i - F (σ i), x (σ i)⟫ := by
      simp only [inner_sub_right, inner_sub_left, sum_sub_distrib]
      rw [shift]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have h := real_inner_le_norm (F i - F (σ i)) (x (σ i))
      exact h.trans (mul_le_of_le_one_right (norm_nonneg _) (hx _))

end OMA.S_mo_361933
