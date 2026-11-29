import OffsetComplement
import Eighteen

/-! Finite abelian realizability on the fifth narrow triangle-deficit band. -/
namespace TriangleRegular
open Finset SimpleGraph
open scoped Classical

/-- A finite abelian Cayley realization, with a zero-free symmetric connection set. -/
def AbelianRealizes (r c : ℕ) : Prop :=
  ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (_ : DecidableEq A) (S : Finset A),
    0∉S ∧ (∀ x∈S, -x∈S) ∧ IsTriangleRegular (addCayley (S : Set A)) r c

theorem offset_sixteen_abelian_necessary {r c : ℕ} (realized : AbelianRealizes r c)
    (band : 2*(r.choose 2-c)+16=5*r) (large : 1200≤r) : 18 ∣ r+6 := by
  obtain ⟨A,instG,instF,instD,S,_,_,reg⟩ := realized
  obtain ⟨B,T,card,zero,neg,rt⟩ := offset_sixteen_cayley_subgroup (S : Set A) reg band large
  have nine := cayley_two_triangles_nine_dvd T zero neg (rt.triangles_eq 0)
  rw [←Nat.card_eq_fintype_card,card] at nine
  omega

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]

private noncomputable def antiGenerators (S : Set A) : Finset A :=
  univ.filter (fun h : A => h≠0 ∧ ¬(addCayley S).Adj 0 h)

private theorem anti_eq (S : Set A) :
    (addCayley S)ᶜ = addCayley (antiGenerators S : Set A) := by
  classical
  ext x y
  have translated (u v : A) :
      (addCayley S).Adj 0 (-u+v) ↔ (addCayley S).Adj u v := by
    have h := addCayley_adj_add_iff_right (s:=S) (d:=u) (u:=0) (v:=(-u+v))
    simpa using h.symm
  rw [compl_adj,addCayley_adj (antiGenerators S : Set A)]
  change (x≠y ∧ ¬(addCayley S).Adj x y) ↔ x≠y ∧ (-x+y∈antiGenerators S ∨ -y+x∈antiGenerators S)
  simp only [antiGenerators,mem_filter,mem_univ,true_and,translated]
  constructor
  · rintro ⟨ne,ad⟩
    exact ⟨ne,Or.inl ⟨fun z => ne (neg_add_eq_zero.mp z),ad⟩⟩
  · rintro ⟨ne,h⟩
    exact ⟨ne,h.elim (fun p => p.2) (fun p ad => p.2 ad.symm)⟩

/-- Complementing a sparse Cayley realization on the prescribed number of
vertices gives the required source-faithful dense Cayley realization. -/
theorem abelian_offset_of_sparse (S : Finset A) {r c : ℕ}
    (sparse : IsTriangleRegular (addCayley (S : Set A)) 5 2)
    (order : Fintype.card A=r+6) (band : 2*(r.choose 2-c)+16=5*r) (large : 1200≤r) :
    AbelianRealizes r c := by
  let G := addCayley (S : Set A)
  have card : Fintype.card A=5+r+1 := by omega
  obtain ⟨deg,deficit⟩ := complement_deficit G sparse card
  have dense : IsTriangleRegular Gᶜ r c := by
    refine ⟨deg,?_⟩
    intro x
    have d := deficit x
    rw [show Nat.choose 5 2=10 by decide] at d
    omega
  let T := antiGenerators (S : Set A)
  have zero : (0:A)∉T := by simp [T,antiGenerators]
  have neg (x : A) (hx : x∈T) : -x∈T := by
    simp only [T,antiGenerators,mem_filter,mem_univ,true_and] at hx ⊢
    refine ⟨neg_ne_zero.mpr hx.1,?_⟩
    intro e
    have t := (addCayley_adj_add_iff_right (s:=(S:Set A)) (d:=x) (u:=0) (v:=-x)).mpr e
    apply hx.2
    simpa using t.symm
  exact ⟨A,inferInstance,inferInstance,inferInstance,T,zero,neg,regular_transport (anti_eq _) dense⟩
/-- The abelian spectrum at this dense offset is exactly one residue class. -/
theorem offset_sixteen_abelian_iff {r c : ℕ} (band : 2*(r.choose 2-c)+16=5*r)
    (large : 1200≤r) : AbelianRealizes r c ↔ 18 ∣ r+6 := by
  refine ⟨fun real => offset_sixteen_abelian_necessary real band large,?_⟩
  rintro ⟨m,hm⟩
  obtain ⟨A,g,F,D,S,card,sparse⟩ := cayley_five_two_eighteen_mul m (by omega)
  exact abelian_offset_of_sparse S sparse (card.trans hm.symm) band large

end TriangleRegular
