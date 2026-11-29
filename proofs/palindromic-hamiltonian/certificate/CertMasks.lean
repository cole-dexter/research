/- Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
import PalAffineCodes
import NormalizeScalar

/-! Semantics of bit-defined subsets of the lexicographic permutation table. -/
namespace PalindromeHamiltonian.Certificate

noncomputable def asElem (i : Nat) : FourLetters := element ⟨i%24,Nat.mod_lt _ (by decide)⟩

theorem asElem_fin (i : Fin 24) : asElem i.val = element i := by
  unfold asElem
  congr 1
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem asElem_zero : asElem 0 = 1 := (asElem_fin 0).trans element_zero

theorem asElem_inj {i j : Nat} (hi : i<24) (hj : j<24) :
    asElem i = asElem j ↔ i=j := by
  rw [asElem_fin (⟨i,hi⟩ : Fin 24),asElem_fin (⟨j,hj⟩ : Fin 24),element.injective.eq_iff]
  exact Fin.mk.injEq .. |>.to_iff

theorem asElem_mul {i j : Nat} (hi : i<24) (hj : j<24) :
    asElem (mulCode i j) = asElem i * asElem j := by
  rw [asElem_fin (⟨_,mulCode_lt hi hj⟩ : Fin 24),asElem_fin (⟨i,hi⟩ : Fin 24),
    asElem_fin (⟨j,hj⟩ : Fin 24)]
  exact element_mul ⟨i,hi⟩ ⟨j,hj⟩

theorem asElem_inv {i : Nat} (h : i<24) : asElem (invCode i) = (asElem i)⁻¹ := by
  rw [asElem_fin (⟨_,invCode_lt h⟩ : Fin 24),asElem_fin (⟨i,h⟩ : Fin 24)]
  exact element_inv ⟨i,h⟩

theorem repCode_spec {c : Nat} (h : c<4) : repCode c < 24 ∧ repCode c ≠ 0 := by
  have spec : ∀ i : Fin 4, repCode i.val < 24 ∧ repCode i.val ≠ 0 := by decide
  exact spec ⟨c,h⟩

noncomputable def maskSet (m : Nat) : Finset FourLetters :=
  (Finset.univ.filter fun i : Fin 24 => m.testBit i.val).map element.toEmbedding

theorem mem_mask_fin (m : Nat) (i : Fin 24) : element i ∈ maskSet m ↔ m.testBit i.val := by
  simp [maskSet]

theorem mem_mask {m i : Nat} (h : i<24) : asElem i ∈ maskSet m ↔ m.testBit i := by
  rw [asElem_fin (⟨i,h⟩ : Fin 24),mem_mask_fin]

def insideBit (m p i : Nat) : Bool := m.testBit i && (i != 0) && (i != p)

theorem mem_inside {m p i : Nat} (hp : p<24) (hi : i<24) :
    asElem i ∈ ((maskSet m).erase 1).erase (asElem p) ↔ insideBit m p i := by
  simp only [Finset.mem_erase,mem_mask hi,insideBit,Bool.and_eq_true,bne_iff_ne]
  rw [←asElem_zero]
  simp only [ne_eq,asElem_inj hi (by decide : 0<24), asElem_inj hi hp]
  tauto

theorem affCode_lt {a b i : Nat} (ha : a<24) (hb : b<24) (hi : i<24) : affCode a b i < 24 := by
  rw [affCode_eq ha hb hi]
  exact mulCode_lt (mulCode_lt ha hi) hb

theorem asElem_aff {a b i : Nat} (ha : a<24) (hb : b<24) (hi : i<24) :
    asElem (affCode a b i) = asElem a * asElem i * asElem b := by
  rw [affCode_eq ha hb hi,asElem_mul (mulCode_lt ha hi) hb,asElem_mul ha hi]

theorem mask_affine {m p m' a b : Nat} (hp : p<24) (ha : a<24) (hb : b<24)
    (bits : ∀ i : Fin 24, insideBit m p i.val = m'.testBit (affCode a b i.val)) :
    (((maskSet m).erase 1).erase (asElem p)).image (fun z => asElem a*z*asElem b) = maskSet m' := by
  have correspondence (z : FourLetters) : z ∈ ((maskSet m).erase 1).erase (asElem p) ↔
      asElem a*z*asElem b ∈ maskSet m' := by
    obtain ⟨i,rfl⟩ := element.surjective z
    rw [←asElem_fin i,mem_inside hp i.isLt,←asElem_aff ha hb i.isLt,mem_mask (affCode_lt ha hb i.isLt),bits]
  ext z
  constructor
  · rintro h
    obtain ⟨v,mem,rfl⟩ := Finset.mem_image.mp h
    exact (correspondence v).mp mem
  · intro hz
    let v := (asElem a)⁻¹ * z * (asElem b)⁻¹
    have hit : asElem a*v*asElem b = z := by simp [v,mul_assoc]
    exact Finset.mem_image.mpr ⟨v,(correspondence v).mpr (hit ▸ hz),hit⟩

end PalindromeHamiltonian.Certificate
