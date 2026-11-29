import FlipComponents
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Structure of all minimum-order extremal flip graphs.
Co-authors and owners are Cole Dexter and GPT 6.2 Astra. -/
namespace FlipGraph

variable {V : Type*} [Fintype V] {g : Coloring V}

/-- The distinct blue connected components, represented by their vertex sets. -/
noncomputable def componentSets (g : Coloring V) : Finset (Finset V) := by
  classical exact Finset.univ.image (neighbors (BlueBlock g))

/-- At equality every blue component is a complete blue graph, and between
any two components the red edges pair their vertices bijectively. -/
theorem equality_characterization [Nonempty V] {b r : Nat} (game : IsFlip g b r)
    (hb : 3≤b) (hr : b+1<r) (rigid : Rigid g) (minimal : Fintype.card V=(b+1)*(r+1)) :
    (componentSets g).card = r+1 ∧
    (∀ x : V, (neighbors (BlueBlock g) x).card = b+1) ∧
    (∀ x y : V, ¬BlueBlock g x y → ∃! z, BlueBlock g y z ∧ g.red x z) := by
  classical
  let B := neighbors (BlueBlock g)
  let C := componentSets g
  have belongs (x : V) : B x ∈ C := Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have rep {S : Finset V} (hs : S∈C) : ∃ x : V, B x=S := by
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hs
    exact ⟨x,hx⟩
  have equiv := block_equivalence game hb rigid
  have same (x y : V) : B x=B y ↔ BlueBlock g x y := by
    constructor
    · intro h
      have hy : y∈B y := mem_neighbors.mpr (block_refl g y)
      rw [← h] at hy
      exact mem_neighbors.mp hy
    · exact block_vertices_eq game hb rigid
  have sumCard : ∑ S ∈ C, S.card = Fintype.card V := by
    have f := Finset.card_eq_sum_card_image B (Finset.univ : Finset V)
    rw [Finset.card_univ] at f
    rw [f]
    apply Finset.sum_congr rfl
    intro S hs
    obtain ⟨x,rfl⟩ := rep hs
    congr 1
    ext z
    simp [B,same]
    exact ⟨equiv.symm,equiv.symm⟩
  have bound (x : V) : b+1 ≤ (B x).card := by
    dsimp [B]
    obtain ⟨h,_⟩|⟨h,_⟩ := blue_component_classification game hb rigid x <;> omega
  let redSets (x : V) := (neighbors g.red x).image B
  have cardRed (x : V) : (redSets x).card = r := by
    apply Eq.trans _ (game.red_degree x)
    apply Finset.card_image_iff.mpr
    intro u hu v hv eq
    exact red_in_block_unique rigid (mem_neighbors.mp hu) (mem_neighbors.mp hv) ((same u v).mp eq)
  have redSub (x : V) : redSets x ⊆ C := by
    intro S hs
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hs
    exact belongs z
  have countBound (t : Nat) (low : ∀ x : V, t≤(B x).card) :
      C.card*t ≤ Fintype.card V := by
    rw [← sumCard]
    calc
      C.card*t = ∑ _S ∈ C, t := by simp
      _ ≤ _ := Finset.sum_le_sum (fun S hs => by obtain ⟨x,rfl⟩ := rep hs; exact low x)
  have small : ∃ x, (B x).card=b+1 := by
    by_contra! h
    have big := countBound (b+2) (fun x => by have := bound x; have := h x; omega)
    let v : V := Classical.arbitrary V
    have many := Finset.card_le_card (redSub v)
    rw [cardRed] at many
    have num := Nat.le_trans (Nat.mul_le_mul_right (b+2) many) big
    rw [minimal] at num
    grind
  have emptyInternal (x : V) (small : (B x).card=b+1) : B x ∉ redSets x := by
    intro member
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp member
    have blue := blue_component_classification game hb rigid x
    rcases blue with ⟨_,clique⟩ | ⟨big,_⟩
    · have red := mem_neighbors.mp hy
      have xy := equiv.symm ((same y x).mp eq)
      have ne : x≠y := by rintro rfl; exact g.red_irrefl _ red
      exact g.disjoint (clique x y (equiv.refl _) xy ne) red
    · dsimp [B] at small; omega
  have rich (x : V) : insert (B x) (redSets x) ⊆ C := Finset.insert_subset (belongs x) (redSub x)
  have number : C.card=r+1 := by
    obtain ⟨x,hx⟩ := small
    have lower := Finset.card_le_card (rich x)
    rw [Finset.card_insert_of_notMem (emptyInternal x hx),cardRed] at lower
    have upper := countBound (b+1) bound
    rw [minimal,Nat.mul_comm (b+1) (r+1)] at upper
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right upper (by omega)) lower
  have uniform (x : V) : (B x).card=b+1 := by
    by_contra h
    have lt : b+1 < (B x).card := by have := bound x; omega
    have diff : (∑ _S ∈ C, (b+1)) < ∑ S ∈ C, S.card := Finset.sum_lt_sum
      (fun S hs => by obtain ⟨y,rfl⟩ := rep hs; exact bound y) ⟨B x,belongs x,lt⟩
    rw [sumCard,minimal] at diff
    simp [number,Nat.mul_comm] at diff
  refine ⟨number,uniform,?_⟩
  intro x y distinct
  have filled : insert (B x) (redSets x) = C := by
    apply Finset.eq_of_subset_of_card_le (rich x)
    rw [Finset.card_insert_of_notMem (emptyInternal x (uniform x)),cardRed,number]
  have byIn := belongs y
  rw [← filled] at byIn
  rcases Finset.mem_insert.mp byIn with clash | has
  · exact False.elim (distinct ((same x y).mp clash.symm))
  obtain ⟨z,red,eq⟩ := Finset.mem_image.mp has
  refine ⟨z,⟨(same y z).mp eq.symm,mem_neighbors.mp red⟩,?_⟩
  rintro u ⟨yu,ru⟩
  exact red_in_block_unique rigid ru (mem_neighbors.mp red)
    (equiv.trans (equiv.symm yu) ((same y z).mp eq.symm))

end FlipGraph
