import SpectrumInducedComplement

/-! Complementation inside blocks separated by a matching.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/

namespace TriangleRegular
open Finset
variable {V : Type*} [DecidableEq V]

private def cutRows (rows : V→Finset V) (H : Finset V) (v : V) : Finset V :=
  if v∈H then H∩rows v else {v}

/-- Each vertex of H has precisely one exterior neighbor, and that neighbor
has only the original vertex as a neighbor in H. The complement inside H then
has doubled deficit smaller by the band index k. -/
theorem matched_complement_identity {rows : V→Finset V} {H : Finset V} {r f : ℕ}
    (self : ∀ v,v∈rows v) (sym : ∀ x y,y∈rows x ↔ x∈rows y)
    (size : ∀ x∈H,(rows x).card=r+1) (holes : ∀ x∈H,(H\rows x).card=f)
    (outer : ∀ x∈H,(rows x\H).card=1)
    (matching : ∀ x∈H,∀ y∈rows x\H,H∩rows y={x})
    {v : V} (hv : v∈H) :
    missing rows (rows v)+missing (antiRows rows H) (antiRows rows H v)+(f+2)=r*(f+2) := by
  let C := cutRows rows H
  have cin (x : V) (hx : x∈H) : C x=H∩rows x := by simp [C,cutRows,hx]
  have cself (x : V) : x∈C x := by by_cases hx:x∈H <;> simp [C,cutRows,hx,self]
  have csym (x y : V) : y∈C x ↔ x∈C y := by
    by_cases ex:x=y
    · subst y; rfl
    by_cases hx:x∈H <;> by_cases hy:y∈H <;>
      simp [C,cutRows,hx,hy,ex,(Ne.symm ex),sym x y]
  have span (x : V) (hx:x∈H) : H\C x=H\rows x := by rw [cin x hx,sdiff_inter_self_left]
  have sized (x : V) (hx:x∈H) : (C x).card=r := by
    have eq := card_sdiff_add_card_inter (rows x) H
    rw [outer x hx,size x hx,inter_comm,←cin x hx] at eq
    omega
  have rp : 0<r := (sized v hv) ▸ card_pos.mpr ⟨v,cself v⟩
  have formula := complement_defect_identity cself csym (r:=r-1)
    (fun x hx => by rw [sized x hx]; omega) (fun x hx => by rw [span x hx,holes x hx])
    (fun x hx => by rw [cin x hx]; exact inter_subset_left) hv
  have incom : antiRows C H = antiRows rows H := by
    funext x
    by_cases hx:x∈H
    · simp only [antiRows,if_pos hx,span x hx]
    · simp only [antiRows,if_neg hx]
  rw [incom] at formula
  let U := C v
  have contained : U⊆H := by rw [show U=H∩rows v from cin v hv]; exact inter_subset_left
  have unchanged : missing C U=missing rows U := by
    unfold missing missBetween
    apply sum_congr rfl
    intro x hx
    rw [cin x (contained hx)]
    congr 1
    ext y
    simp only [mem_sdiff,mem_inter]
    have sy : y∈U → y∈H := fun h => contained h
    tauto
  change missing C U+_=(r-1)*f at formula
  rw [unchanged] at formula
  obtain ⟨y,hy⟩ := card_eq_one.mp (outer v hv)
  have ym : y∈rows v\H := by rw [hy]; exact mem_singleton_self _
  have un : U∪{y}=rows v := by
    rw [show U=H∩rows v from cin v hv,←hy]
    ext x
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have dis : Disjoint U {y} := disjoint_singleton_right.mpr fun h => (mem_sdiff.mp ym).2 (contained h)
  have parts := missing_union rows sym dis
  rw [un] at parts
  have vmem : v∈U := cself v
  have onlyv : U∩rows y={v} := by
    have orig := matching v hv y ym
    ext z
    simp only [mem_inter,mem_singleton]
    constructor
    · intro h
      exact mem_singleton.mp (orig ▸ mem_inter.mpr ⟨contained h.1,h.2⟩)
    · rintro rfl
      exact ⟨vmem,(sym _ y).mp (mem_sdiff.mp ym).1⟩
  have rem := card_sdiff_add_card_inter U (rows y)
  rw [onlyv,card_singleton,show U.card=r from sized v hv] at rem
  have single : missing rows {y}=0 := by simp [missing,missBetween,self]
  have one : missBetween rows {y} U = (U\rows y).card := by simp [missBetween]
  rw [single,one] at parts
  have back : (r-1)*f+f=r*f := by
    simpa only [Nat.add_mul,one_mul] using congrArg (·*f) (show (r-1)+1=r by omega)
  nlinarith only [formula,parts,rem,back]

end TriangleRegular
