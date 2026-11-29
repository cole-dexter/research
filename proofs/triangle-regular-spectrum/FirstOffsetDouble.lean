import SpectrumTuran
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod

/-! The Cartesian product of an arbitrary graph with a single edge.
Triangle degree is unchanged, and ordinary degree increases by one.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular.FirstOffset
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def doubleGraph : SimpleGraph (Bool × V) where
  Adj p q := (p.1=q.1 ∧ G.Adj p.2 q.2) ∨ (p.1≠q.1 ∧ p.2=q.2)
  symm := ⟨by rintro a b (⟨x,y⟩|⟨x,y⟩)
              · exact Or.inl ⟨x.symm,y.symm⟩
              · exact Or.inr ⟨x.symm,y.symm⟩⟩
  loopless := ⟨by rintro x (⟨_,h⟩|⟨h,_⟩)
                  · exact G.irrefl h
                  · exact h rfl⟩

instance : DecidableRel (doubleGraph G).Adj := fun _ _ =>
  inferInstanceAs (Decidable ((_=_ ∧ G.Adj _ _) ∨ (_≠_ ∧ _=_)))

private theorem double_neighbors (b : Bool) (v : V) :
    (doubleGraph G).neighborFinset (b,v) =
      insert (!b,v) ({b} ×ˢ G.neighborFinset v) := by
  ext ⟨i,w⟩
  simp only [mem_neighborFinset,mem_insert,mem_product,mem_singleton,Prod.mk.injEq]
  change (b=i ∧ G.Adj v w ∨ b≠i ∧ v=w) ↔ _
  cases b <;> cases i <;> simp [eq_comm]

set_option maxHeartbeats 1500000 in
theorem double_parameters {d c : ℕ} (hg : IsTriangleRegular G d c) :
    IsTriangleRegular (doubleGraph G) (d+1) c := by
  have opposite (b : Bool) (v : V) : (!b,v) ∉ ({b} ×ˢ G.neighborFinset v) := by simp
  refine ⟨?_,?_⟩
  · rintro ⟨b,v⟩
    rw [←card_neighborFinset_eq_degree,double_neighbors,card_insert_of_notMem (opposite b v)]
    simp [hg.degree_eq]
  rintro ⟨b,v⟩
  let H := doubleGraph G
  have same (u : V) : H.neighborFinset (b,u) ∩ H.neighborFinset (b,v) =
      if u=v then H.neighborFinset (b,v) else {b} ×ˢ (G.neighborFinset u ∩ G.neighborFinset v) := by
    split_ifs with h
    · subst u; simp
    ext ⟨i,w⟩
    simp only [H,double_neighbors,mem_inter,mem_insert,mem_product,mem_singleton,Prod.mk.injEq]
    cases i <;> cases b <;> simp_all
  have opp : H.neighborFinset (!b,v) ∩ H.neighborFinset (b,v) = ∅ := by
    ext ⟨i,w⟩
    simp only [H,double_neighbors,mem_inter,mem_insert,mem_product,mem_singleton,Prod.mk.injEq,
      notMem_empty,iff_false]
    cases i <;> cases b <;> simp <;> aesop
  let F (w : Bool × V) := (H.neighborFinset w ∩ H.neighborFinset (b,v)).card
  have s : ∑ w ∈ H.neighborFinset (b,v), F w = 2*trianglesAt H (b,v) := sum_common H _
  rw [show H.neighborFinset (b,v)=_ from double_neighbors G b v,
    sum_insert (opposite b v),sum_product,sum_singleton] at s
  have z : F (!b,v)=0 := by simp [F,opp]
  rw [z,zero_add] at s
  change (∑ u ∈ G.neighborFinset v,(H.neighborFinset (b,u) ∩ H.neighborFinset (b,v)).card) = _ at s
  have ex : (∑ u ∈ G.neighborFinset v,(H.neighborFinset (b,u) ∩ H.neighborFinset (b,v)).card) =
      ∑ u ∈ G.neighborFinset v,(G.neighborFinset u ∩ G.neighborFinset v).card := by
    apply sum_congr rfl
    intro u hu
    have ne := (G.mem_neighborFinset ..).mp hu
    simp [same,ne.ne.symm]
  rw [ex,sum_common G v,hg.triangles_eq] at s
  change trianglesAt H (b,v)=c
  omega

end TriangleRegular.FirstOffset
