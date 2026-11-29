import SpectrumArithmetic
import SpectrumBlocks

/-! Constancy of the two boundary degrees on one nonempty class.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular
open Finset TriangleSpectrum
variable {V : Type*} [DecidableEq V]

theorem class_balance (H S : Finset V) :
    H.card + (S\H).card = S.card + (H\S).card := by
  have a := card_sdiff_add_card_inter H S
  have b := card_sdiff_add_card_inter S H
  rw [inter_comm S H] at b
  omega

theorem data_of_class (rows : V → Finset V) (H : Finset V) (u : V) (hu : u∈H)
    (r δ T : ℕ) (narrow : 3*T^2<r+1) (size : ∀ v, (rows v).card=r+1)
    (tail : (rows u\H).card≤T) (holes : (H\rows u).card≤T)
    (bounds : ∀ v∈H, 2*δ ≤ missing rows H+2*(r+1)*(rows v\H).card ∧
       missing rows H+2*(r+1)*(rows v\H).card ≤ 2*δ+6*T^2) :
    LocalSpectrumData r δ T := by
  have balance (v : V) := class_balance H (rows v)
  simp only [size] at balance
  have same (v : V) (hv : v∈H) : (H\rows v).card = (H\rows u).card := by
    have a := constant_of_close narrow (bounds v hv).1 (bounds v hv).2 (bounds u hu).1 (bounds u hu).2
    have b := balance v
    have c := balance u
    omega
  have counted : missing rows H = H.card*(H\rows u).card := by
    unfold missing missBetween
    exact (sum_congr rfl same).trans (by simp)
  refine ⟨(rows u\H).card,(H\rows u).card,H.card,tail,holes,balance u,?_⟩
  simpa only [←counted] using bounds u hu

end TriangleRegular
