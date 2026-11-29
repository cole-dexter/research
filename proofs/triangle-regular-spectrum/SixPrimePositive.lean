import AffineThrees
import TwoThrees

/-! Cayley realizations with five neighbors and two incident triangles
on six times every prime congruent to one modulo three. -/
namespace TriangleRegular
open SimpleGraph

theorem cayley_five_two_six_mul_prime (p:Nat) (hp:p.Prime) (res:p%3=1) :
    ∃ (G:Type) (_:Group G) (_:Fintype G) (_:DecidableEq G) (S:Finset G),
      Fintype.card G=6*p ∧ IsTriangleRegular (mulCayley (S:Set G)) 5 2 := by
  classical
  obtain ⟨H,instH,finH,A,B,hH,ha,hb,dis⟩ := AffineThrees.exists_group p hp res
  obtain ⟨S,reg⟩ := two_threes_cayley A B ha hb dis
  refine ⟨H×Multiplicative (ZMod 2),inferInstance,inferInstance,inferInstance,S,?_,reg⟩
  rw [Fintype.card_prod,hH]
  have h : Fintype.card (Multiplicative (ZMod 2))=2 := by decide +kernel
  rw [h]
  omega

#print axioms cayley_five_two_six_mul_prime
end TriangleRegular
