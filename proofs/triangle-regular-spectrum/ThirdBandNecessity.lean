import SpectrumRecursive
import SpectrumFirstOffset
import TriangleIncidence

/-! Necessary arithmetic conditions throughout the third separated triangle band.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/

namespace TriangleRegular
open Finset SimpleGraph

def ThirdBandAllowed (r η : ℕ) : Prop :=
  (η=0 ∧ 4∣r) ∨ (η=3 ∧ 2∣r-1) ∨ (η=4 ∧ 6∣r+4) ∨ (η=6 ∧ 2∣r)

theorem third_band_necessary {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r c η : ℕ}
    (reg : IsTriangleRegular G r c) (large : 2048<r)
    (offset : 2*(r.choose 2-c)+η=3*r) (bound : η≤6) : ThirdBandAllowed r η := by
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  have sep : 128*(3+1)^2<r := by omega
  rw [mul_comm 3 r] at offset
  by_cases z : η=0
  · left
    refine ⟨z,(center_components_exact (G:=G) reg (k:=3) (by simpa [z] using offset) sep u).1⟩
  by_cases lo : η≤3
  · obtain ⟨value,opt⟩ := first_offset_necessary G reg (by decide : 2≤3) sep offset (by omega) lo
    right; left
    refine ⟨value,?_⟩
    rcases opt with h|h
    · exact h
    · exact False.elim ((by decide : ¬Even 3) h.1)
  let H := cluster (closedRow G) (r+1) u
  let J := (G.induce (H : Set V))ᶜ
  obtain ⟨mem,loc⟩ := recursive_shell G reg sep offset (by omega) (Or.inr le_rfl) u
  let : Nonempty (H : Set V) := ⟨⟨u,mem⟩⟩
  right; right
  rcases loc with ⟨card,degree,form⟩|⟨_,form⟩
  · have one := form (⟨u,mem⟩ : (H : Set V))
    change 2*(3-trianglesAt J _)=η at one
    by_cases four : η=4
    · left
      have regJ : IsTriangleRegular J 3 1 := by
        refine ⟨degree,?_⟩
        intro x
        have each := form x
        change 2*(3-trianglesAt J x)=η at each
        omega
      have div := cubic_order_six J (reg:=regJ)
      have cnt : Fintype.card (H : Set V)=H.card := Fintype.card_coe _
      change H.card=r+1+3 at card
      exact ⟨four,by rwa [cnt,card] at div⟩
    · right
      have six : η=6 := by omega
      refine ⟨six,?_⟩
      omega
  · have each := form (⟨u,mem⟩ : (H : Set V))
    change 2*(0-trianglesAt J _)+3=η at each
    omega

end TriangleRegular
