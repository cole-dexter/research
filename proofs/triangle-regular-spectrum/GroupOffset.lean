import OffsetComplement
import GroupTriples
import SixPrime

/-! A group-theoretic obstruction to every Cayley realization of the specified
triangle parameters, with no commutativity assumption. -/
noncomputable section
namespace TriangleRegular
open SimpleGraph Finset
open scoped Classical

def CayleyRealizes (r c : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G) (S : Finset G),
    1∉S ∧ (∀ x∈S,x⁻¹∈S) ∧ IsTriangleRegular (mulCayley (S : Set G)) r c

/-- At offset sixteen, any Cayley realization forces at least four nonidentity
elements killed by cubing in a group of order exactly r+6. -/
theorem offset_sixteen_group_obstruction {r c : ℕ} (realized : CayleyRealizes r c)
    (band : 2*(r.choose 2-c)+16=5*r) (large : 1200≤r) :
    ∃ (W : Type) (_ : Group W) (_ : Fintype W) (_ : DecidableEq W),
      Fintype.card W=r+6 ∧
      4 ≤ (univ.filter (fun x : W => x≠1 ∧ x^3=1)).card := by
  obtain ⟨A,g,F,D,S,_,_,reg⟩ := realized
  let _ : Fintype (Additive A) := F
  let _ : DecidableEq (Additive A) := D
  let AS : Set (Additive A) := (↑S : Set A)
  have h : IsTriangleRegular (addCayley AS) r c := regular_transport rfl reg
  obtain ⟨B,T,size,zero,inv,regular⟩ := offset_sixteen_cayley_subgroup AS h band large
  let _ : Fintype (Multiplicative B) := inferInstanceAs (Fintype B)
  let _ : DecidableEq (Multiplicative B) := inferInstanceAs (DecidableEq B)
  let T' : Finset (Multiplicative B) := T
  have good : IsTriangleRegular (mulCayley (T' : Set (Multiplicative B))) 5 2 := regular_transport rfl regular
  have one : (1:Multiplicative B)∉T' := zero
  have inverse : ∀ x∈T',x⁻¹∈T' := inv
  have count := four_order_three_of_two_triangles T' one inverse (good.triangles_eq 1)
  refine ⟨Multiplicative B,inferInstance,inferInstance,inferInstance,?_,count⟩
  rw [←Nat.card_eq_fintype_card]
  exact size
/-- For large q=6p with p equal to two modulo three, no finite group gives a
Cayley realization on the prescribed dense band. -/
theorem offset_sixteen_no_cayley_six_prime {r c p : ℕ}
    (band : 2*(r.choose 2-c)+16=5*r) (large : 1200≤r) (order : r+6=6*p)
    (prime : p.Prime) (residue : p%3=2) : ¬ CayleyRealizes r c := by
  intro given
  obtain ⟨G,_g,_F,_D,card,four⟩ := offset_sixteen_group_obstruction given band large
  have upper := cube_root_bound_six_prime (G:=G) p prime (by omega) residue (card.trans order)
  omega

#print axioms offset_sixteen_no_cayley_six_prime
end TriangleRegular
