import SpectrumComplement
import TriangleGraph

namespace TriangleRegular
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
private theorem map_missing {W : Type*} [DecidableEq W] (e : W ↪ V)
    (A : W→Finset W) (B : V→Finset V) (comm : ∀ x,(A x).map e=B (e x)) (U : Finset W) :
    missing B (U.map e)=missing A U := by
  unfold missing missBetween
  rw [sum_map]
  apply sum_congr rfl
  intro x _
  rw [←comm,←map_sdiff,card_map]

private theorem map_anti_closed (H : Finset V) (x : (H : Set V)) :
    (closedRow (G.induce (H : Set V))ᶜ x).map (Function.Embedding.subtype _) =
       antiRows (closedRow G) H x.val := by
  have hx : x.val∈H := x.property
  ext y
  simp only [mem_map,Function.Embedding.subtype_apply,mem_closedRow,compl_adj,induce_adj,
    antiRows,if_pos hx,mem_insert,mem_sdiff]
  constructor
  · rintro ⟨z,(rfl|⟨ne,na⟩),rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨z.property,fun h => h.elim (fun eq => ne (Subtype.ext eq.symm)) na⟩
  · rintro (rfl|⟨hy,na⟩)
    · exact ⟨x,Or.inl rfl,rfl⟩
    · exact ⟨⟨y,hy⟩,Or.inr ⟨fun he => na (Or.inl (congrArg Subtype.val he).symm),
        fun adj => na (Or.inr adj)⟩,rfl⟩

/-- The closed-neighborhood missing count of the block complement is its actual
doubled triangle deficit, whether or not the original graph has exterior edges. -/
theorem induced_complement_counts {k : ℕ} (H : Finset V)
    (holes : ∀ x∈H,(H\closedRow G x).card=k) :
    let J := (G.induce (H : Set V))ᶜ
    (∀ x,J.degree x=k) ∧ ∀ x : (H : Set V),
      missing (antiRows (closedRow G) H) (antiRows (closedRow G) H x.val) =
        2*(k.choose 2-trianglesAt J x) := by
  let J := (G.induce (H : Set V))ᶜ
  let A := antiRows (closedRow G) H
  let e := Function.Embedding.subtype (·∈(H : Set V))
  have map_eq (x : (H : Set V)) : (closedRow J x).map e=A (e x) := map_anti_closed G H x
  have self (v : V) : v∈closedRow G v := mem_insert_self _ _
  have deg (x : (H : Set V)) : J.degree x=k := by
    have eq := congrArg card (map_eq x)
    rw [card_map,card_closedRow] at eq
    change J.degree x+1=(antiRows (closedRow G) H x.val).card at eq
    rw [anti_card self x.property,holes x.val x.property] at eq
    omega
  refine ⟨deg,?_⟩
  intro x
  have mapped := map_missing e (closedRow J) A map_eq (closedRow J x)
  rw [map_eq] at mapped
  exact mapped.trans (closedRow_missing J k deg x)

/-- Inside an isolated finite block, complementation exchanges the two degrees and
the two doubled triangle deficits sum to their product. -/
theorem induced_complement_deficit {r c k : ℕ} (H : Finset V) (reg : IsTriangleRegular G r c)
    (inside : ∀ x∈H, closedRow G x⊆H) (holes : ∀ x∈H,(H\closedRow G x).card=k) :
    let J := (G.induce (H : Set V))ᶜ
    (∀ x,J.degree x=k) ∧ ∀ x,2*(r.choose 2-c)+2*(k.choose 2-trianglesAt J x)=r*k := by
  let J := (G.induce (H : Set V))ᶜ
  let A := antiRows (closedRow G) H
  let e := Function.Embedding.subtype (·∈(H : Set V))
  have map_eq (x : (H : Set V)) : (closedRow J x).map e=A (e x) := map_anti_closed G H x
  have self (v : V) : v∈closedRow G v := mem_insert_self _ _
  have deg (x : (H : Set V)) : J.degree x=k := by
    have eq := congrArg card (map_eq x)
    rw [card_map,card_closedRow] at eq
    change J.degree x+1=(antiRows (closedRow G) H x.val).card at eq
    rw [anti_card self x.property,holes x.val x.property] at eq
    omega
  refine ⟨deg,?_⟩
  intro x
  have data := complement_defect_identity self (fun a b => closedRow_symm G b a)
    (fun a _ => regular_card G reg a) holes inside x.property
  have left : missing (closedRow G) (closedRow G x.val)=2*(r.choose 2-c) := regular_missing G reg _
  have mapped := map_missing e (closedRow J) A map_eq (closedRow J x)
  rw [map_eq] at mapped
  have right : missing (closedRow J) (closedRow J x) = 2*(k.choose 2-trianglesAt J x) :=
    closedRow_missing J k deg x
  rw [left] at data
  change 2*(r.choose 2-c)+missing A (A (e x))=r*k at data
  rwa [mapped,right] at data

/-- Whole-graph form of the complement formula. -/
theorem complement_deficit {r c k : ℕ} (reg : IsTriangleRegular G r c)
    (order : Fintype.card V=r+k+1) :
    (∀ x,Gᶜ.degree x=k) ∧ ∀ x,2*(r.choose 2-c)+2*(k.choose 2-trianglesAt Gᶜ x)=r*k := by
  have self (v : V) : v∈closedRow G v := mem_insert_self _ _
  have holes (x : V) : (univ\closedRow G x).card=k := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,regular_card G reg,order]; omega
  have eq : antiRows (closedRow G) univ=closedRow Gᶜ := by
    funext x; ext y
    by_cases ne : y=x
    · subst y; simp [anti_self]
    · simp [antiRows,mem_closedRow,ne,Ne.symm ne]
  have deg (x : V) : Gᶜ.degree x=k := by
    have cc := anti_card (H:=univ) self (mem_univ x)
    rw [eq,card_closedRow,holes] at cc
    omega
  refine ⟨deg,?_⟩
  intro x
  have data := complement_defect_identity self (fun a b => closedRow_symm G b a)
    (fun a _ => regular_card G reg a) (fun a _ => holes a) (fun a _ => subset_univ _) (mem_univ x)
  rw [eq] at data
  have h1 : missing (closedRow G) (closedRow G x)=2*(r.choose 2-c) := regular_missing G reg _
  have h2 : missing (closedRow Gᶜ) (closedRow Gᶜ x)=2*(k.choose 2-trianglesAt Gᶜ x) :=
    closedRow_missing Gᶜ k deg x
  rwa [h1,h2] at data

theorem induced_complement_five_two {r c : ℕ} (H : Finset V) (reg : IsTriangleRegular G r c)
    (inside : ∀ x∈H, closedRow G x⊆H) (holes : ∀ x∈H,(H\closedRow G x).card=5)
    (offset : 2*(r.choose 2-c)+16=5*r) : IsTriangleRegular (G.induce (H : Set V))ᶜ 5 2 := by
  obtain ⟨deg,spec⟩ := induced_complement_deficit G H reg inside holes
  refine ⟨deg,?_⟩
  intro x
  have eq := spec x
  rw [show Nat.choose 5 2=10 by decide,mul_comm r 5] at eq
  omega

end TriangleRegular
