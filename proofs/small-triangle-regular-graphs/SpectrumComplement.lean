import SpectrumBlocks

/-! Complementation of regular neighborhood systems on isolated blocks.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/

namespace TriangleRegular
open Finset
variable {V : Type*} [DecidableEq V]

/-- Closed complement rows on a block. Outside the designated block the vertices
are isolated, so the relation is symmetric on the whole ambient type. -/
def antiRows (rows : V → Finset V) (H : Finset V) (x : V) : Finset V :=
  if x∈H then insert x (H\rows x) else {x}

theorem anti_self (rows : V → Finset V) (H : Finset V) (x : V) : x∈antiRows rows H x := by
  by_cases h:x∈H <;> simp [antiRows,h]

theorem anti_symm {rows : V → Finset V} (sym : ∀ x y, y∈rows x ↔ x∈rows y)
    (H : Finset V) (x y : V) : y∈antiRows rows H x ↔ x∈antiRows rows H y := by
  by_cases ex:x=y
  · subst y; rfl
  by_cases hx:x∈H <;> by_cases hy:y∈H <;>
    simp [antiRows,hx,hy,ex,Ne.symm ex,sym x y]

theorem anti_subset (rows : V → Finset V) (H : Finset V) {x : V} (hx : x∈H) :
    antiRows rows H x⊆H := by
  simp [antiRows,hx,insert_subset_iff,sdiff_subset]

theorem anti_card {rows : V → Finset V} (self : ∀ x, x∈rows x) {H : Finset V}
    {x : V} (hx : x∈H) : (antiRows rows H x).card=(H\rows x).card+1 := by
  simp [antiRows,hx,self]

/-- An isolated regular block and its complement have complementary doubled deficits
whose sum is the product of their degrees. This applies unchanged to a whole graph. -/
theorem complement_defect_identity {rows : V → Finset V}
    (self : ∀ x, x∈rows x) (sym : ∀ x y, y∈rows x ↔ x∈rows y)
    {H : Finset V} {r k : ℕ} (size : ∀ x∈H, (rows x).card=r+1)
    (holes : ∀ x∈H, (H\rows x).card=k) (inside : ∀ x∈H, rows x⊆H)
    {u : V} (hu : u∈H) :
    missing rows (rows u) + missing (antiRows rows H) (antiRows rows H u)=r*k := by
  let S := rows u
  let F := H\S
  let A := antiRows rows H
  have cardF : F.card=k := holes u hu
  have un : S∪F=H := by
    ext x
    change (x∈S∪(H\S)) ↔ x∈H
    simp only [mem_union,mem_sdiff]
    have subs : x∈S → x∈H := fun h => inside u hu h
    tauto
  have dis : Disjoint S F := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 h1
  have cH := card_union_of_disjoint dis
  rw [un,cardF,show S.card=r+1 from size u hu] at cH
  have total : missing rows H=H.card*k := (sum_congr rfl holes).trans (by simp)
  have eS := missing_union rows sym dis
  rw [un,total] at eS
  have FH : missBetween rows F H = k*k := by
    change (∑ x∈F,(H\rows x).card)=k*k
    calc
      _ = ∑ _x∈F,k := sum_congr rfl (fun x hx => holes x (mem_sdiff.mp hx).1)
      _ = _ := by rw [sum_const,nsmul_eq_mul,cardF]; rfl
  rw [←un,miss_union_right rows sym F dis] at FH
  change missBetween rows F S + missing rows F=k*k at FH
  have diag : u∉F := fun z => (mem_sdiff.mp z).2 (self u)
  have eU : A u=insert u F := by simp [A,antiRows,hu,F,S]
  have bad (x : V) (hx : x∈F) : u∈A x := by
    have xx := (mem_sdiff.mp hx).1
    have nx : u∉rows x := fun h => (mem_sdiff.mp hx).2 ((sym u x).mpr h)
    simp [A,antiRows,xx,hu,nx]
  have trimmed : missing A (A u)=missing A F := by
    rw [eU]
    unfold missing missBetween
    rw [sum_insert diag]
    have zero : insert u F \ A u = ∅ := by rw [←eU]; simp
    rw [zero,card_empty,zero_add]
    apply sum_congr rfl
    intro x hx
    congr 1
    ext y
    simp only [mem_sdiff,mem_insert]
    by_cases eq:y=u
    · subst y; simp [bad x hx]
    · simp [eq]
  have p (x : V) (hx : x∈F) :
      (F\A x).card+(F\rows x).card+1=F.card := by
    have xx : x∈H := (mem_sdiff.mp hx).1
    have eq : insert x (F\A x)=F∩rows x := by
      ext y
      simp only [A,antiRows,if_pos xx,mem_insert,mem_sdiff,mem_inter]
      have sub : F⊆H := sdiff_subset
      have xp := self x
      constructor
      · rintro (rfl|⟨hy,hn⟩)
        · exact ⟨hx,xp⟩
        · exact ⟨hy,by by_contra nh; exact hn (Or.inr ⟨sub hy,nh⟩)⟩
      · rintro ⟨hy,hr⟩
        by_cases e:y=x
        · exact Or.inl e
        · exact Or.inr ⟨hy,fun h => h.elim e (fun z => z.2 hr)⟩
    have dd := congrArg card eq
    rw [card_insert_of_notMem (fun z => (mem_sdiff.mp z).2 (anti_self _ _ x))] at dd
    change (F\A x).card+1=(F∩rows x).card at dd
    have bal := card_sdiff_add_card_inter F (rows x)
    omega
  have sum := sum_congr rfl p
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at sum
  change missing A F+missing rows F+F.card=F.card*F.card at sum
  rw [cardF] at sum
  change missing rows S+missing A (A u)=r*k
  rw [trimmed]
  nlinarith only [cH,eS,FH,sum,congrArg (·*k) cH]

end TriangleRegular
