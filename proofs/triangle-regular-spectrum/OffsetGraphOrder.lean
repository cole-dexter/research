import SparseOrders
import OffsetComplement
import FirstOffsetExistence

/-! Necessary and sufficient congruence for unrestricted fifth-band offset sixteen.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular
open SimpleGraph Finset Separation FirstOffset
open scoped Classical

theorem offset_sixteen_graph_iff {r c : ℕ} (large : 1200≤r)
    (band : 2*(r.choose 2-c)+16=5*r) : FirstOffset.Realized r c ↔ 6∣r+6 := by
  classical
  constructor
  · rintro ⟨n,G,hG⟩
    let u : Fin (n+1) := 0
    let H := cluster (closedRow G) (r+1) u
    obtain ⟨card, sparse⟩ := offset_sixteen_block G hG band large u
    have condition := six_dvd_of_five_two _ sparse
    change 6 ∣ Fintype.card (H : Set (Fin (n+1))) at condition
    rw [← Nat.card_eq_fintype_card] at condition
    change 6 ∣ Nat.card (↥H) at condition
    rw [Nat.card_eq_fintype_card,Fintype.card_coe] at condition
    change H.card=r+6 at card
    simpa [card] using condition
  · intro divides
    obtain ⟨V,F,D,G,decision,qn,hG⟩ := sparse_realization (r+6) (by omega) divides
    let : Fintype V := F
    let : DecidableEq V := D
    let : DecidableRel G.Adj := decision
    let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have spec := complement_deficit G hG (show Fintype.card V=5+r+1 by omega)
    apply FirstOffset.realize Gᶜ
    refine ⟨spec.1,fun v => ?_⟩
    have e := spec.2 v
    rw [show 2*(Nat.choose 5 2 - 2)=16 by decide] at e
    omega

#print axioms offset_sixteen_graph_iff
end TriangleRegular
