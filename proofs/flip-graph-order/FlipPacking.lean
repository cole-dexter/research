import FlipComponents
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/
namespace FlipGraph

private noncomputable def block {V : Type*} [Fintype V] (g : Coloring V) (v : V) :
    Finset V := neighbors (BlueBlock g) v

private theorem base_size {V : Type*} [Fintype V] [DecidableEq V] {g : Coloring V} {b r : ℕ}
    (game : IsFlip g b r) (v : V) : (insert v (neighbors g.blue v)).card = b+1 := by
  classical
  have hn : v ∉ neighbors g.blue v := by simpa using g.blue_irrefl v
  rw [Finset.card_insert_of_notMem hn,game.blue_degree v]

private theorem base_subset {V : Type*} [Fintype V] [DecidableEq V] {g : Coloring V} (v : V) :
    insert v (neighbors g.blue v) ⊆ block g v := by
  classical
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact mem_neighbors.mpr (Or.inl rfl)
  · exact mem_neighbors.mpr (Or.inr (Or.inl (mem_neighbors.mp h)))

private theorem pack {V : Type*} [Fintype V] {g : Coloring V} (equiv : Equivalence (BlueBlock g))
    (reps : Finset V) (t : ℕ)
    (apart : ∀ x ∈ reps, ∀ y ∈ reps, BlueBlock g x y → x=y)
    (small : ∀ x ∈ reps, t ≤ (block g x).card) : reps.card*t ≤ Fintype.card V := by
  classical
  have hd : (reps : Set V).PairwiseDisjoint (block g) := by
    intro x hx y hy ne
    refine Finset.disjoint_left.mpr ?_
    intro z hxz hyz
    exact ne (apart x hx y hy (equiv.trans (mem_neighbors.mp hxz) (equiv.symm (mem_neighbors.mp hyz))))
  calc
    reps.card*t = ∑ _x ∈ reps, t := by simp
    _ ≤ ∑ x ∈ reps, (block g x).card := Finset.sum_le_sum small
    _ = (reps.biUnion (block g)).card := (Finset.card_biUnion hd).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- Any rigid endpoint coloring either has a blue clique component, or
each block contains an extra matched vertex beyond a closed blue star. -/
theorem packing_lower {V : Type*} [Fintype V] [Nonempty V] {g : Coloring V} {b r : ℕ}
    (game : IsFlip g b r) (hb : 3 ≤ b) (degree : b+1 ≤ r) (rigid : Rigid g) :
    (b+1)*(r+1) ≤ Fintype.card V := by
  classical
  have eqv := block_equivalence game hb rigid
  by_cases exists_pure : ∃ v, ∀ x, g.red v x → ¬BlueBlock g v x
  · obtain ⟨v,pure⟩ := exists_pure
    let reps := insert v (neighbors g.red v)
    have count : reps.card=r+1 := by
      dsimp [reps]
      rw [Finset.card_insert_of_notMem (by simpa using g.red_irrefl v),game.red_degree v]
    have hp := pack eqv reps (b+1) (by
      intro x hx y hy h
      rcases Finset.mem_insert.mp hx with rfl | rx
      · rcases Finset.mem_insert.mp hy with rfl | ry
        · rfl
        · exact False.elim (pure y (mem_neighbors.mp ry) h)
      · rcases Finset.mem_insert.mp hy with rfl | ry
        · exact False.elim (pure x (mem_neighbors.mp rx) (eqv.symm h))
        · exact red_in_block_unique rigid (mem_neighbors.mp rx) (mem_neighbors.mp ry) h)
      (by intro x _; rw [← base_size game x]; exact Finset.card_le_card (base_subset x))
    simpa [count,Nat.mul_comm] using hp
  · push Not at exists_pure
    let v : V := Classical.arbitrary V
    have hp := pack eqv (neighbors g.red v) (b+2) (by
      intro x hx y hy h
      exact red_in_block_unique rigid (mem_neighbors.mp hx) (mem_neighbors.mp hy) h)
      (by
        intro x _
        obtain ⟨y,red,same⟩ := exists_pure x
        let s := insert x (neighbors g.blue x)
        have hy : y ∉ s := by
          intro h
          rcases Finset.mem_insert.mp h with rfl | hblue
          · exact g.red_irrefl _ red
          · exact g.disjoint (mem_neighbors.mp hblue) red
        have inc : insert y s ⊆ block g x := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hs
          · exact mem_neighbors.mpr same
          · exact base_subset x hs
        have hs := Finset.card_le_card inc
        rw [Finset.card_insert_of_notMem hy,show s.card=b+1 from base_size game x] at hs
        exact hs)
    rw [game.red_degree v] at hp
    have mul : (b+1)*(r+1) ≤ r*(b+2) := by
      calc
        (b+1)*(r+1) = r*(b+1)+(b+1) := by rw [Nat.mul_succ,Nat.mul_comm (b+1) r]
        _ ≤ r*(b+1)+r := Nat.add_le_add_left degree _
        _ = r*(b+2) := (Nat.mul_succ r (b+1)).symm
    exact mul.trans hp

end FlipGraph
