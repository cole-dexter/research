import AutS4
import PalindromeRigidity
import PalTranslations
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Counting palindromic Hamiltonian step sequences modulo group automorphisms.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace PalindromeHamiltonian
set_option maxHeartbeats 35000
set_option maxRecDepth 600

variable {G : Type*} [Group G] [DecidableEq G] [Fintype G]

/-- The automorphism action on the full set of rooted Hamiltonian words.
The endpoint may move along with its word. -/
instance wordAction (k : ℕ) : MulAction (MulAut G) ↥(hamiltonWords (G:=G) k) where
  smul f w := ⟨w.val.map f, mapped_mem_hamiltonWords f w.property⟩
  one_smul w := by apply Subtype.ext; exact List.map_id _
  mul_smul f h w := by
    apply Subtype.ext
    change w.val.map (⇑(f * h)) = (w.val.map h).map f
    rw [List.map_map]
    rfl

private theorem action_free {k : ℕ} (f : MulAut G) (w : ↥(hamiltonWords (G:=G) k))
    (fixed : f • w = w) : f=1 := by
  apply automorphism_eq_one_of_fixed_word w.val
  · intro z
    have hv := ((mem_hamiltonWords k w.val).mp w.property).2.2.2 z
    simpa only [one_mul] using vertex_is_prefix 1 w.val z hv
  · exact congrArg Subtype.val fixed

/-- The orbit relation is the equivalence on words induced by acting on
every step with the same group automorphism. -/
def WordOrbits (G : Type*) [Group G] [DecidableEq G] [Fintype G] (k : ℕ) :=
  Quotient (MulAction.orbitRel (MulAut G) ↥(hamiltonWords (G:=G) k))

private theorem free_action_card {S X : Type*} [Group S] [Fintype S] [Fintype X]
    [MulAction S X] (free : ∀ g : S, ∀ x : X, g • x=x → g=1) :
    Nat.card X = Nat.card (Quotient (MulAction.orbitRel S X)) * Nat.card S := by
  classical
  let Ω := Quotient (MulAction.orbitRel S X)
  let : Fintype Ω := Fintype.ofFinite Ω
  let _ (g : S) : Fintype (MulAction.fixedBy X g) := Fintype.ofFinite _
  have empty (g : S) (ne : g≠1) : Fintype.card (MulAction.fixedBy X g) = 0 := by
    have : IsEmpty (MulAction.fixedBy X g) :=
      ⟨fun x => ne (free g x.val x.property)⟩
    exact Fintype.card_eq_zero
  have eq := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group S X
  rw [Finset.sum_eq_single 1 (fun g _ ne => empty g ne) (by simp)] at eq
  have uno : Fintype.card (MulAction.fixedBy X (1:S))=Fintype.card X :=
    Fintype.card_congr ⟨Subtype.val,fun x => ⟨x,one_smul _ _⟩,fun _ => rfl,fun _ => rfl⟩
  rw [uno] at eq
  simpa only [Nat.card_eq_fintype_card] using eq

theorem hamiltonian_orbit_factor (k : ℕ) :
    (hamiltonWords (G:=G) k).card = Nat.card (WordOrbits G k) * Nat.card (MulAut G) := by
  have eq := free_action_card (free := @action_free G _ _ _ k)
  rw [Nat.card_eq_fintype_card (α:=↥(hamiltonWords (G:=G) k)),Fintype.card_coe] at eq
  exact eq

theorem orbit_count_of_order (k a : ℕ) (size : Nat.card (MulAut G) = a) (positive : 0<a) :
    Nat.card (WordOrbits G k) = (∑ y : G, count k Finset.univ 1 y) / a := by
  have factor := hamiltonian_orbit_factor (G:=G) k
  rw [size] at factor
  rw [total_eq_card]
  exact (Nat.mul_div_cancel _ positive).symm.trans (congrArg (fun n => n/a) factor.symm)

/-- Specializing the generic orbit count with an inferred proposition avoids reducing the finite enumeration of all words. -/
theorem s4_orbit_count : type_of% (orbit_count_of_order (G:=Four.G) 11 24 Four.automorphism_count (by decide)) :=
  orbit_count_of_order (G:=Four.G) 11 24 Four.automorphism_count (by decide)

#print axioms s4_orbit_count
end PalindromeHamiltonian
