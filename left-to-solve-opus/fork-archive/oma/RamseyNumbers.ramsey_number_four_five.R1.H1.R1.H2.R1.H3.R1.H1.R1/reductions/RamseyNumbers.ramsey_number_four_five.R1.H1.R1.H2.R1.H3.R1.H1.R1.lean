import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! The step is a statement about four 7-vertex graphs; each hypothesis is the same statement for one of
them (a gluing instance of the R(4,5) proof against the first (4,4)-Ramsey graph on 16 vertices). -/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1

/-- The gluing instance for the graph with mask 236608. -/
def H1 : Prop :=
  ∀ w : Fin (2 ^ 112),
    ∃ (c : Bool) (s : Finset (Fin 7)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → (236608 : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j →
        (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, w.val.testBit (16 * i.val + j.val) = c

/-- The gluing instance for the graph with mask 332992. -/
def H2 : Prop :=
  ∀ w : Fin (2 ^ 112),
    ∃ (c : Bool) (s : Finset (Fin 7)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → (332992 : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j →
        (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, w.val.testBit (16 * i.val + j.val) = c

/-- The gluing instance for the graph with mask 368064. -/
def H3 : Prop :=
  ∀ w : Fin (2 ^ 112),
    ∃ (c : Bool) (s : Finset (Fin 7)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → (368064 : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j →
        (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, w.val.testBit (16 * i.val + j.val) = c

/-- The gluing instance for the graph with mask 396480. -/
def H4 : Prop :=
  ∀ w : Fin (2 ^ 112),
    ∃ (c : Bool) (s : Finset (Fin 7)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → (396480 : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j →
        (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, w.val.testBit (16 * i.val + j.val) = c

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1
