import ThirdBandNecessity
import ThirdBandCycle
import ThirdBandTriangles

/-! Complete realization criterion in the third separated triangle-deficit band.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/

namespace TriangleRegular
open Finset SimpleGraph FirstOffset

private theorem complement_realized {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r c k d : ℕ} (reg : IsTriangleRegular G k d)
    (order : Fintype.card V=k+r+1) (pos : 0<r.choose 2-c)
    (offset : 2*(k.choose 2-d)+2*(r.choose 2-c)=k*r) : Realized r c := by
  obtain ⟨degree,counts⟩ := complement_deficit G reg order
  apply realize Gᶜ
  refine ⟨degree,?_⟩
  intro x
  have q := counts x
  omega

/-- Complete degree-three-band spectrum, including the two endpoints and all interior offsets. -/
theorem third_band_iff (r c η : ℕ) (large : 2048<r)
    (offset : 2*(r.choose 2-c)+η=3*r) (bound : η≤6) :
    Realized r c ↔ ThirdBandAllowed r η := by
  classical
  constructor
  · rintro ⟨n,G,reg⟩
    exact third_band_necessary G reg large offset bound
  intro h
  have pos : 0<r.choose 2-c := by omega
  rcases h with ⟨z,div⟩|⟨three,div⟩|⟨four,div⟩|⟨six,div⟩
  · obtain ⟨m,hm⟩ := div
    have mp : 1≤m := by omega
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le' mp
    have order : (u+1)*(3+1)=r := by omega
    have reg := balanced_turan_parameters u 3
    have calcF := equipartite_center u 3
    rw [order] at calcF reg
    have eq : (u+1).choose 2*(3+1)^2=c := by omega
    rw [eq] at reg
    exact realize _ reg
  · apply first_offset_construct r 3 c (by omega) (by decide) _ (Or.inl div)
    omega
  · obtain ⟨m,hm⟩ := div
    have mp : 0<m := by omega
    let : Nonempty (Fin m) := ⟨⟨0,mp⟩⟩
    let J := doubleGraph (triangleCopies m)
    refine complement_realized J (double_parameters _ (triangleCopies_parameters m)) ?_ pos ?_
    · change Fintype.card (Bool × (Fin m × Fin 3))=3+r+1
      simp; omega
    · change 2*(3-1)+2*(r.choose 2-c)=3*r
      omega
  · obtain ⟨m,hm⟩ := div
    have mp : 2≤m := by omega
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le' mp
    let J := doubleGraph (cycleGraph (u+4))
    refine complement_realized J (double_parameters _ (long_cycle_parameters u)) ?_ pos ?_
    · change Fintype.card (Bool × Fin (u+4))=3+r+1
      simp; omega
    · change 2*(3-0)+2*(r.choose 2-c)=3*r
      omega

#print axioms third_band_iff
end TriangleRegular
