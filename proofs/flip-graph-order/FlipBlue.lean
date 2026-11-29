import FlipCore
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Prod

/-! A regular multipartite blue graph obtained by deleting disjoint bipartite
perfect matchings. Co-authors and owners are Cole Dexter and GPT 6.2 Astra. -/
namespace FlipGraph

/-- Number the vertices separately on the two equal halves of the part labels. -/
private def packHalves (s m : ℕ) :
    (Fin s ⊕ Fin s) × Fin m ≃ Fin (s*m) ⊕ Fin (s*m) where
  toFun
    | (.inl i,j) => .inl (finProdFinEquiv (i,j))
    | (.inr i,j) => .inr (finProdFinEquiv (i,j))
  invFun
    | .inl u => (.inl (finProdFinEquiv.symm u).1,(finProdFinEquiv.symm u).2)
    | .inr u => (.inr (finProdFinEquiv.symm u).1,(finProdFinEquiv.symm u).2)
  left_inv := by rintro ⟨i|i,j⟩ <;> simp
  right_inv := by
    rintro (u|u)
    · exact congrArg Sum.inl (finProdFinEquiv.apply_symm_apply u)
    · exact congrArg Sum.inr (finProdFinEquiv.apply_symm_apply u)

private def codeHalves (s m : ℕ) :
    Fin (s+s) × Fin m ≃ Fin (s*m) ⊕ Fin (s*m) :=
  (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl _)).trans (packHalves s m)

/-- Translation from the left half to the right, with its inverse on the return. -/
private def opposite {n : ℕ} [NeZero n] (i : Fin n) : Fin n ⊕ Fin n → Fin n ⊕ Fin n
  | .inl u => .inr (u+i)
  | .inr u => .inl (u-i)

private theorem opposite_twice {n : ℕ} [NeZero n] (i : Fin n) (x : Fin n ⊕ Fin n) :
    opposite i (opposite i x)=x := by cases x <;> simp [opposite]

private theorem opposite_injective {n : ℕ} [NeZero n] (x : Fin n ⊕ Fin n) :
    Function.Injective (fun i : Fin n => opposite i x) := by
  intro i j eq
  cases x with
  | inl u => exact add_left_cancel (Sum.inr.inj eq)
  | inr u => exact sub_right_inj.mp (Sum.inl.inj eq)

private theorem opposite_part {s m : ℕ} [NeZero (s*m)] (i : Fin (s*m))
    (x : Fin (s*m) ⊕ Fin (s*m)) :
    ((codeHalves s m).symm x).1 ≠ ((codeHalves s m).symm (opposite i x)).1 := by
  cases x with
  | inl u =>
    intro eq
    change finSumFinEquiv (Sum.inl _) = finSumFinEquiv (Sum.inr _) at eq
    cases finSumFinEquiv.injective eq
  | inr u =>
    intro eq
    change finSumFinEquiv (Sum.inr _) = finSumFinEquiv (Sum.inl _) at eq
    cases finSumFinEquiv.injective eq

/-- Every allowed deficiency can be removed from the complete t-partite graph.
The cutoff 2m is sufficient because each half has at least 2m vertices. -/
theorem exists_regular_blue (t m b : ℕ) (even : Even t) (ht : 4≤t) (hm : 0<m)
    (hb : b≤(t-1)*m) (hd : (t-1)*m-b≤2*m) :
    ∃ B : (Fin t × Fin m) → (Fin t × Fin m) → Prop,
      (∀ {x y}, B x y → B y x) ∧ (∀ x, ¬ B x x) ∧
      (∀ {x y}, B x y → x.1 ≠ y.1) ∧ ∀ x, (neighbors B x).card=b := by
  classical
  obtain ⟨s,rfl⟩ := even
  let V := Fin (s+s) × Fin m
  let d := (s+s-1)*m-b
  have ss : 2≤s := by omega
  let : NeZero (s*m) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) hm)⟩
  have cap : d ≤ s*m := hd.trans (Nat.mul_le_mul_right m ss)
  let E := codeHalves s m
  let translate (i : Fin d) (x : V) : V := E.symm (opposite (Fin.castLE cap i) (E x))
  have inv (i : Fin d) (x : V) : translate i (translate i x)=x := by
    simp [translate,opposite_twice]
  have inj (x : V) : Function.Injective (fun i : Fin d => translate i x) := by
    intro i j h
    have e := opposite_injective (E x) (E.symm.injective h)
    exact Fin.ext (congrArg (fun u : Fin (s*m) => u.val) e)
  have part (i : Fin d) (x : V) : x.1≠(translate i x).1 := by
    have e := opposite_part (Fin.castLE cap i) (E x)
    simpa only [E,Equiv.symm_apply_apply,translate] using e
  let removed (x : V) := Finset.univ.image (fun i : Fin d => translate i x)
  have deleted (x y : V) : y ∈ removed x ↔ x ∈ removed y := by
    have go (a b : V) (h : b ∈ removed a) : a ∈ removed b := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,inv i a⟩
    exact ⟨go x y,go y x⟩
  let B (x y : V) : Prop := x.1 ≠ y.1 ∧ y ∉ removed x
  refine ⟨B, fun {x y} h => ⟨h.1.symm,fun h' => h.2 ((deleted x y).mpr h')⟩,
    fun x h => h.1 rfl, fun {x y} h => h.1,?_⟩
  intro x
  let pool : Finset (Fin (s+s) × Fin m) := (Finset.univ.erase x.1) ×ˢ Finset.univ
  have pool_iff (y : Fin (s+s) × Fin m) : y ∈ pool ↔ x.1 ≠ y.1 := by
    dsimp only [pool]
    rw [Finset.mem_product]
    simp [ne_comm]
  have sub : removed x ⊆ pool := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact (pool_iff _).mpr (part i x)
  have diff : neighbors B x = pool \ removed x := by
    ext y
    simp only [mem_neighbors,Finset.mem_sdiff,pool_iff,B]
  have sizePool : pool.card=(s+s-1)*m := by
    dsimp only [pool]
    rw [Finset.card_product,Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have sizeCut : (removed x).card=d := by
    simp [removed,Finset.card_image_of_injective _ (inj x)]
  rw [diff,Finset.card_sdiff_of_subset sub,sizePool,sizeCut]
  dsimp [d]
  omega

end FlipGraph
