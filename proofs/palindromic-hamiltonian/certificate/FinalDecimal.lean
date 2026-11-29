/- Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
import PacketWindows
import PalClassSum
import PalOrbits
namespace PalindromeHamiltonian.Certificate.Data
open Finset

private theorem full_mask : maskSet 16777215 = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  obtain ⟨i,rfl⟩ := element.surjective x
  rw [mem_mask_fin]
  have all : ∀ j : Fin 24, Nat.testBit 16777215 j.val = true := by decide +kernel
  exact all i

private theorem orbits_from_total {G : Type*} [Group G] [DecidableEq G] [Fintype G] (k a n : ℕ)
    (ha : 0<a) (o : Nat.card (MulAut G) = a) (t : (hamiltonWords (G:=G) k).card = n) :
    Nat.card (WordOrbits G k) = n/a :=
  (orbit_count_of_order k a o ha).trans (congrArg (· / a) ((total_eq_card k).trans t))

theorem s4_decimals_of_pass (h : Good 0 rowCount) :
    (hamiltonWords (G:=FourLetters) 11).card = 764135616 ∧
    Nat.card (WordOrbits FourLetters 11) = 31838984 := by
  have root0 : rows 295792 = ⟨11,0,16777215,44589360⟩ := by decide +kernel
  have h0 := all_values h 295792 (by decide)
  rw [root0] at h0
  change 44589360 = count 11 (maskSet 16777215) 1 (asElem 1) at h0
  have E0 : asElem 1 = element (1 : Fin 24) := asElem_fin (1 : Fin 24)
  rw [full_mask,E0] at h0
  have root1 : rows 295793 = ⟨11,1,16777215,18574068⟩ := by decide +kernel
  have h1 := all_values h 295793 (by decide)
  rw [root1] at h1
  change 18574068 = count 11 (maskSet 16777215) 1 (asElem 3) at h1
  have E1 : asElem 3 = element (3 : Fin 24) := asElem_fin (3 : Fin 24)
  rw [full_mask,E1] at h1
  have root2 : rows 295794 = ⟨11,2,16777215,31469376⟩ := by decide +kernel
  have h2 := all_values h 295794 (by decide)
  rw [root2] at h2
  change 31469376 = count 11 (maskSet 16777215) 1 (asElem 7) at h2
  have E2 : asElem 7 = element (7 : Fin 24) := asElem_fin (7 : Fin 24)
  rw [full_mask,E2] at h2
  have root3 : rows 295795 = ⟨11,3,16777215,42266464⟩ := by decide +kernel
  have h3 := all_values h 295795 (by decide)
  rw [root3] at h3
  change 42266464 = count 11 (maskSet 16777215) 1 (asElem 9) at h3
  have E3 : asElem 9 = element (9 : Fin 24) := asElem_fin (9 : Fin 24)
  rw [full_mask,E3] at h3
  have total := s4_words_by_classes
  rw [←h0,←h1,←h2,←h3] at total
  refine ⟨total,?_⟩
  exact orbits_from_total (G:=FourLetters) 11 24 764135616 (by decide) Four.automorphism_count total
end PalindromeHamiltonian.Certificate.Data
