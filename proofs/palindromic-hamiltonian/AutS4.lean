import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.SetTheory.Cardinal.Finite

/-! The cycle and a neighbouring transposition determine each automorphism of S₄.
Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/
namespace PalindromeHamiltonian
namespace Four

abbrev G := Equiv.Perm (Fin 4)
def c : G := finRotate 4
def t : G := Equiv.swap 0 (c 0)

private theorem ext (f h : MulAut G) (hc : f c = h c) (ht : f t = h t) : f=h := by
  have hg : Subgroup.closure ({c,t} : Set G) = ⊤ :=
    Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate (n:=2)) (support_finRotate (n:=2)) 0
  have eq := MonoidHom.eq_of_eqOn_dense (f:=f.toMonoidHom) (g:=h.toMonoidHom) hg (by
    intro x hx
    rcases hx with rfl | ht'
    · exact hc
    · obtain rfl := ht'; exact ht)
  exact MulEquiv.toMonoidHom_injective eq

def pairs : Finset (G × G) := Finset.univ.filter fun p =>
  p.1^4=1 ∧ p.1^2≠1 ∧ p.2^2=1 ∧ (p.1*p.2)^3=1

private theorem pair_count : pairs.card = 24 := by decide +kernel

private theorem separated : ∀ p q : G, (MulAut.conj p) c = (MulAut.conj q) c →
    (MulAut.conj p) t = (MulAut.conj q) t → p=q := by decide +kernel

theorem automorphism_count : Nat.card (MulAut G) = 24 := by
  classical
  let Φ : MulAut G → ↥pairs := fun f => ⟨(f c,f t), by
    simp only [pairs,Finset.mem_filter,Finset.mem_univ,true_and]
    have hc : c^4=1 := by decide +kernel
    have hc' : c^2≠1 := by decide +kernel
    have ht : t^2=1 := by decide +kernel
    have hct : (c*t)^3=1 := by decide +kernel
    refine ⟨by rw [← map_pow,hc,map_one],?_,by rw [← map_pow,ht,map_one],?_⟩
    · rw [←map_pow,←map_one f]
      exact fun ht => hc' (f.injective ht)
    · rw [←map_mul,←map_pow,hct,map_one]⟩
  have hi : Function.Injective Φ := by
    intro f h he
    have he' : (f c,f t)=(h c,h t) := congrArg Subtype.val he
    exact ext _ _ (congrArg Prod.fst he') (congrArg Prod.snd he')
  have lo := Nat.card_le_card_of_injective (MulAut.conj (G:=G)) (by
    intro p q eq
    exact separated p q (DFunLike.congr_fun eq c) (DFunLike.congr_fun eq t))
  have up := Nat.card_le_card_of_injective Φ hi
  have cp : Nat.card ↥pairs = 24 := by rw [Nat.card_eq_fintype_card,Fintype.card_coe,pair_count]
  rw [cp] at up
  have n : Nat.card G = 24 := by rw [Nat.card_eq_fintype_card,Fintype.card_perm]; decide
  omega

#print axioms automorphism_count
end Four
end PalindromeHamiltonian
