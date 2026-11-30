import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H2_R2

/-! Each of the two first-red positions is split on two further points, so that every
case has a finite certificate small enough for one kernel-checked file. -/

-- Credit: @cole-dexter

namespace OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2_H4_R1

/-- Second red at 96, with 74 or 86 red. -/
def H1 : Prop :=
  ∀ c : Nat → Bool, c 88 = true → c 96 = true →
    (∀ q : Nat, 88 < q → q < 96 → c q = false) →
    (c 74 = true ∨ c 86 = true) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 181 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

/-- Second red at 96, with 74 and 86 blue. -/
def H2 : Prop :=
  ∀ c : Nat → Bool, c 88 = true → c 96 = true →
    (∀ q : Nat, 88 < q → q < 96 → c q = false) →
    c 74 = false → c 86 = false →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 181 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

/-- Second red at 97, with 71 or 75 red. -/
def H3 : Prop :=
  ∀ c : Nat → Bool, c 88 = true → c 97 = true →
    (∀ q : Nat, 88 < q → q < 97 → c q = false) →
    (c 71 = true ∨ c 75 = true) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 181 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

/-- Second red at 97, with 71 and 75 blue. -/
def H4 : Prop :=
  ∀ c : Nat → Bool, c 88 = true → c 97 = true →
    (∀ q : Nat, 88 < q → q < 97 → c q = false) →
    c 71 = false → c 75 = false →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 181 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2.H4 := by
  intro h1 h2 h3 h4 c p hp anchor red blue
  rcases hp with rfl | rfl
  · by_cases x : c 74 = true
    · exact h1 c anchor red blue (Or.inl x)
    · by_cases y : c 86 = true
      · exact h1 c anchor red blue (Or.inr y)
      · exact h2 c anchor red blue (by simpa using x) (by simpa using y)
  · by_cases x : c 71 = true
    · exact h3 c anchor red blue (Or.inl x)
    · by_cases y : c 75 = true
      · exact h3 c anchor red blue (Or.inr y)
      · exact h4 c anchor red blue (by simpa using x) (by simpa using y)

end OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2_H4_R1
