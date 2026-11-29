import Std

/-! Soundness of indexed counting certificates with repeated child indices.
Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/

namespace PalindromeHamiltonian

/-- In row i, a terminal value is represented by a constant and the transitions
by a list. Repeated child indices count with their full multiplicity. -/
def rowSum (base : Nat) (children : List Nat) (values : Nat → Nat) : Nat :=
  base + (children.map values).sum

/-- A locally checked finite table with strictly smaller child indices gives
the semantic value at every row. The semantic recurrence is required only
for rows actually present in the table. -/
theorem checked_dag_values (n : Nat) (children : Nat → List Nat) (base table semantic : Nat → Nat)
    (smaller : ∀ i < n, ∀ j ∈ children i, j < i)
    (localCheck : ∀ i < n, table i = rowSum (base i) (children i) table)
    (meaning : ∀ i < n, semantic i = rowSum (base i) (children i) semantic) :
    ∀ i < n, table i = semantic i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    rw [localCheck i hi, meaning i hi]
    have same : (children i).map table = (children i).map semantic := by
      apply List.map_congr_left
      intro j hj
      have hji := smaller i hi j hj
      exact ih j hji (Nat.lt_trans hji hi)
    simp [rowSum, same]

end PalindromeHamiltonian
