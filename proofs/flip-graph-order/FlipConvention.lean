import FlipCore

/-! Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/

/-! Every edge of a simple undirected graph contributes two ordered incidences. -/
namespace FlipGraph

private theorem filter_insert_size {V : Type*} [DecidableEq V] (rel : V → V → Prop)
    [DecidableRel rel] {s : Finset V} {a : V} (ha : a ∉ s) (x : V) :
    ((insert a s).filter (rel x)).card = (s.filter (rel x)).card + if rel x a then 1 else 0 := by
  by_cases h : rel x a
  · simp [Finset.filter_insert,h,ha]
  · simp [Finset.filter_insert,h]

/-- Each unoriented edge in an induced subgraph contributes twice. -/
theorem orderedEdges_even {V : Type*} (rel : V → V → Prop)
    (sym : ∀ {x y}, rel x y → rel y x) (irr : ∀ x, ¬rel x x) (s : Finset V) :
    ∃ m, orderedEdges rel s = 2*m := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp [orderedEdges]⟩
  | insert a s ha ih =>
    obtain ⟨k,hk⟩ := ih
    have flip (x : V) : (if rel x a then 1 else 0 : ℕ) = if rel a x then 1 else 0 := by
      by_cases h : rel x a
      · simp [h,sym h]
      · simp [h,show ¬rel a x from fun q => h (sym q)]
    refine ⟨k + (s.filter (rel a)).card, ?_⟩
    unfold orderedEdges at hk ⊢
    rw [Finset.sum_insert ha, filter_insert_size rel ha a]
    simp only [irr a,if_false,Nat.add_zero]
    simp_rw [filter_insert_size rel ha,flip]
    rw [Finset.sum_add_distrib,hk]
    have hs : (∑ j ∈ s, if rel a j then 1 else 0 : ℕ) = (s.filter (rel a)).card := by
      rw [← Finset.sum_filter]
      simp
    rw [hs]
    omega

/-- Doubled local edge counts give exactly the ordinary strict inequality
between the numbers of unordered edges described in the source question. -/
theorem more_blue_iff {V : Type*} (g : Coloring V) (s : Finset V) :
    orderedEdges g.red s + 2 ≤ orderedEdges g.blue s ↔
      orderedEdges g.red s / 2 < orderedEdges g.blue s / 2 := by
  obtain ⟨a,ha⟩ := orderedEdges_even g.red g.red_symm g.red_irrefl s
  obtain ⟨b,hb⟩ := orderedEdges_even g.blue g.blue_symm g.blue_irrefl s
  omega

end FlipGraph
