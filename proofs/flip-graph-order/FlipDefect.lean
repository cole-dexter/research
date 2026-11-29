import FlipCore

/-! Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/
namespace FlipGraph

/-- Ordered blue wedges with a missing closing edge and ordered red wedges with a closing edge. -/
noncomputable def badWedge {V : Type*} (g : Coloring V) (v x y : V) : ℕ := by
  classical
  exact (if x ≠ y ∧ ¬g.adj x y ∧ g.blue v x ∧ g.blue v y then 1 else 0) +
    (if g.adj x y ∧ g.red v x ∧ g.red v y then 1 else 0)

end FlipGraph
