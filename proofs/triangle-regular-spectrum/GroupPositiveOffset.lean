import GroupOffset

/-! A sparse Cayley realization and its Cayley complement on the same group. -/
namespace TriangleRegular
open SimpleGraph Finset
open scoped Classical
variable {A : Type} [Group A] [Fintype A] [DecidableEq A]

private noncomputable def remaining (S : Finset A) : Finset A :=
  univ.filter (fun h : A => h≠1 ∧ ¬(mulCayley (S : Set A)).Adj 1 h)

private theorem remaining_eq (S : Finset A) :
    (mulCayley (S : Set A))ᶜ = mulCayley (remaining S : Set A) := by
  ext x y
  have translated (u v : A) :
      (mulCayley (S : Set A)).Adj 1 (u⁻¹*v) ↔ (mulCayley (S : Set A)).Adj u v := by
    have h := mulCayley_adj_mul_iff_right (s:=(S : Set A)) (d:=u) (u:=1) (v:=(u⁻¹*v))
    simpa using h.symm
  rw [compl_adj,mulCayley_adj (remaining S : Set A)]
  change (x≠y ∧ ¬(mulCayley (S : Set A)).Adj x y) ↔ x≠y ∧ (x⁻¹*y∈remaining S ∨ y⁻¹*x∈remaining S)
  simp only [remaining,mem_filter,mem_univ,true_and,translated]
  constructor
  · rintro ⟨ne,ad⟩
    exact ⟨ne,Or.inl ⟨fun z => ne (inv_mul_eq_one.mp z),ad⟩⟩
  · rintro ⟨ne,h⟩
    exact ⟨ne,h.elim (fun p => p.2) (fun p ad => p.2 ad.symm)⟩

theorem group_offset_of_sparse (S : Finset A) {r c : ℕ}
    (sparse : IsTriangleRegular (mulCayley (S : Set A)) 5 2)
    (order : Fintype.card A=r+6) (band : 2*(r.choose 2-c)+16=5*r) (large : 1200≤r) :
    CayleyRealizes r c := by
  let G := mulCayley (S : Set A)
  have card : Fintype.card A=5+r+1 := by omega
  obtain ⟨deg,deficit⟩ := complement_deficit G sparse card
  have dense : IsTriangleRegular Gᶜ r c := by
    refine ⟨deg,?_⟩
    intro x
    have d := deficit x
    rw [show Nat.choose 5 2=10 by decide] at d
    omega
  let T := remaining S
  have one : (1:A)∉T := by simp [T,remaining]
  have inv (x : A) (hx : x∈T) : x⁻¹∈T := by
    simp only [T,remaining,mem_filter,mem_univ,true_and] at hx ⊢
    refine ⟨inv_ne_one.mpr hx.1,?_⟩
    intro e
    have t := (mulCayley_adj_mul_iff_right (s:=(S:Set A)) (d:=x) (u:=1) (v:=x⁻¹)).mpr e
    apply hx.2
    simpa using t.symm
  exact ⟨A,inferInstance,inferInstance,inferInstance,T,one,inv,regular_transport (remaining_eq _) dense⟩
end TriangleRegular
