import TriangleGraph
import Mathlib.GroupTheory.Transfer

/-! The third roots of unity in groups of order 6p.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular
open Finset

private theorem sylow_card_once {G : Type*} [Group G] [Finite G] {q : ℕ} [hq : Fact q.Prime]
    (one : q ∣ Nat.card G) (two : ¬q^2 ∣ Nat.card G) (P : Sylow q G) : Nat.card P = q := by
  obtain ⟨k,hk⟩ := P.2.exists_card_eq
  have dvd := P.dvd_card_of_dvd_card one
  have hk1 : k≠0 := by
    rintro rfl
    rw [hk,pow_zero] at dvd
    exact hq.out.ne_one (Nat.dvd_one.mp dvd)
  have hk2 : ¬2≤k := by
    intro h
    exact two ((pow_dvd_pow q h).trans (hk ▸ P.1.card_subgroup_dvd_card))
  have eq : k=1 := by omega
  simpa [eq] using hk

/-- For an odd prime p congruent to 2 modulo 3, there are at most two
nonidentity elements killed by cubing in every group of order 6p. -/
theorem cube_root_bound_six_prime {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (p : ℕ) (prime : p.Prime) (odd : p≠2) (res : p%3=2) (orderG : Fintype.card G=6*p) :
    (Finset.univ.filter (fun x : G => x≠1 ∧ x^3=1)).card ≤ 2 := by
  classical
  have order : Nat.card G=6*p := by simpa only [Nat.card_eq_fintype_card] using orderG
  have pmod := prime.eq_two_or_odd.resolve_left odd
  have divides : 2 ∣ Nat.card G := by rw [order]; omega
  have not_four : ¬2^2 ∣ Nat.card G := by rw [order]; omega
  let P : Sylow 2 G := Classical.choice inferInstance
  have cardP := sylow_card_once divides not_four P
  have cyc : IsCyclic P := isCyclic_of_prime_card cardP
  have minTwo : (Nat.card G).minFac=2 := (Nat.minFac_eq_two_iff _).mpr divides
  let φ := MonoidHom.transferSylow P (cyc.normalizer_le_centralizer minTwo)
  let H := φ.ker
  have complement : H.IsComplement' P.1 := cyc.isComplement' minTwo
  have cardH : Nat.card H = 3*p := by
    have eq := complement.card_mul_card
    rw [cardP,order] at eq
    omega
  have inKer (x : G) (hc : x^3=1) : x∈H := by
    have dx : orderOf (φ x) ∣ Nat.card P := orderOf_dvd_natCard (φ x)
    rw [cardP] at dx
    have twice : (φ x)^2=1 := orderOf_dvd_iff_pow_eq_one.mp dx
    have thrice : (φ x)^3=1 := by rw [←map_pow,hc,map_one]
    change φ x=1
    rwa [show 3=2+1 from rfl,pow_succ,twice,one_mul] at thrice
  let Q : Sylow 3 H := Classical.choice inferInstance
  have cardQ : Nat.card Q=3 := sylow_card_once (by rw [cardH]; omega) (by rw [cardH]; omega) Q
  have idx : Q.index=p := by
    have eq := Q.1.index_mul_card
    rw [cardQ,cardH] at eq
    omega
  have dividesP := Q.card_dvd_index
  rw [idx] at dividesP
  have number : Nat.card (Sylow 3 H)=1 := by
    rcases prime.eq_one_or_self_of_dvd _ dividesP with q|q
    · exact q
    · have congr := card_sylow_modEq_one 3 H
      change Nat.card (Sylow 3 H) % 3 = 1 % 3 at congr
      rw [q,res] at congr
      contradiction
  have uniqueSylow : Subsingleton (Sylow 3 H) := (Nat.card_eq_one_iff_unique.mp number).1
  have inQ (x : H) (hc : x^3=1) : x∈Q := by
    have cyclic : IsPGroup 3 (Subgroup.zpowers x) := isPGroup_iff_card_dvd_pow.mpr
      ⟨1,by rw [Nat.card_zpowers,pow_one]; exact orderOf_dvd_of_pow_eq_one hc⟩
    obtain ⟨Q',le'⟩ := cyclic.exists_le_sylow
    rw [uniqueSylow.elim Q' Q] at le'
    exact le' (Subgroup.mem_zpowers x)
  let T := (Finset.univ : Finset Q).erase 1
  let inc (q : Q) : G := q.val.val
  have sub : (Finset.univ.filter (fun x : G => x≠1 ∧ x^3=1)) ⊆ T.image inc := by
    intro x hx
    obtain ⟨_,ne,hc⟩ := Finset.mem_filter.mp hx
    let xH : H := ⟨x,inKer x hc⟩
    let z : Q := ⟨xH,inQ xH (Subtype.ext hc)⟩
    exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨fun he => ne (congrArg inc he),Finset.mem_univ _⟩,rfl⟩
  have size : T.card=2 := by
    rw [show T.card = (Finset.univ : Finset Q).card-1 from Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,←Nat.card_eq_fintype_card]
    rw [cardQ]
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans size.le)

#print axioms cube_root_bound_six_prime
end TriangleRegular
