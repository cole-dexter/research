import SpectrumRecognition

/-! Structural alternatives in the first interior shell of a separated triangle-deficit band.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/

namespace TriangleRegular
open Finset TriangleSpectrum
variable {V : Type*} [DecidableEq V]

private theorem independent_of_max_missing {rows : V → Finset V} (self : ∀ x, x∈rows x)
    (U : Finset V) (full : missing rows U + U.card=U.card*U.card) :
    ∀ x∈U, ∀ y∈U, x≠y → y∉rows x := by
  have h (x : V) (hx : x∈U) : 1 ≤ (U∩rows x).card :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,self x⟩⟩
  have eq : missing rows U + ∑ x ∈ U, (U ∩ rows x).card = U.card*U.card := by
    unfold missing missBetween
    rw [←sum_add_distrib]
    exact (sum_congr rfl (fun x _ => card_sdiff_add_card_inter U (rows x))).trans (by simp)
  have sums : ∑ _x∈U,(1:ℕ) = ∑ x∈U,(U∩rows x).card := by simp; omega
  intro x hx y hy ne mem
  have one := (sum_eq_sum_iff_of_le h).mp sums x hx
  exact ne ((Finset.card_le_one.mp one.symm.le) x (mem_inter.mpr ⟨hx,self x⟩)
    y (mem_inter.mpr ⟨hy,mem⟩))

/-- A separated band has a common integer index in every neighborhood cluster. -/
theorem shell_index_rows [Fintype V] {rows : V → Finset V} {r δ k η : ℕ}
    (size : ∀ v, (rows v).card=r+1) (self : ∀ v, v∈rows v)
    (sym : ∀ x y, y∈rows x ↔ x∈rows y) (defect : ∀ v, rowLoss rows v=2*δ)
    (offset : 2*δ+η=r*k) (smallOffset : η<r) (large : 128*(k+1)^2<r) :
    Equivalence (Close rows (r+1)) ∧ ∀ u,
      let H := cluster rows (r+1) u
      let a := (rows u\H).card
      let f := (H\rows u).card
      H.card+a=r+1+f ∧ (∀ v∈H,(H\rows v).card=f) ∧ 2*a+f=k ∧ a*(a+f+1)≤η := by
  let T := 4*δ/(r+1)
  have rt : 50*k ≤ r := by nlinarith
  have pr := Nat.mul_le_mul_left r rt
  have small : 100*δ ≤ (r+1)*(r+1) := by nlinarith
  have ts : T ≤ 2*k := by apply Nat.div_le_of_le_mul; nlinarith
  have tt := Nat.mul_le_mul ts ts
  have narrow : 3*T^2 < r+1 := by nlinarith
  refine ⟨close_equivalence (Nat.succ_pos r) size (fun v => (defect v).le) small,?_⟩
  intro u
  let H := cluster rows (r+1) u
  let a := (rows u\H).card
  let f := (H\rows u).card
  obtain ⟨mem,tail,holes,hb,same,bu⟩ := class_counts size sym defect small narrow u
  have su : missing rows (rows u)=2*δ := (rowLoss_eq_missing size u).symm.trans (defect u)
  have near := block_band (r:=r) (δ:=δ) (T:=T) (L:=k+1) (a:=a) (f:=f) (q:=H.card)
    (by omega) (Nat.succ_le_succ (Nat.zero_le k)) tail holes hb bu.1 bu.2
  have sharp := sharp_block sym self mem (size u) (a:=a) rfl same
  rw [su] at sharp
  change 2*δ+a*(a+f+1)+f*f≤r*(2*a+f)+(missing rows (H\rows u)+f) at sharp
  have diag := row_diagonal rows self (H\rows u)
  change missing rows (H\rows u)+f≤f*f at diag
  have identified : 2*a+f=k := by
    have step (x y : ℕ) (h : x<y) : r*x+r≤r*y := by
      simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left r (show x+1≤y by omega)
    rcases lt_trichotomy (2*a+f) k with hl|h|hr
    · have := step _ _ hl
      omega
    · exact h
    · have := step _ _ hr
      omega
  rw [identified,←offset] at sharp
  exact ⟨hb,same,identified,show a*(a+f+1)≤η by omega⟩

/-- In a separated band the entire interval from the center through the first offset
contains only isolated clusters or clusters having exactly one exterior neighbor per vertex.
The latter attain the first offset and induce complete equipartite graphs. -/
theorem first_shell_rows [Fintype V] {rows : V → Finset V} {r δ k η : ℕ}
    (size : ∀ v, (rows v).card=r+1) (self : ∀ v, v∈rows v)
    (sym : ∀ x y, y∈rows x ↔ x∈rows y) (defect : ∀ v, rowLoss rows v=2*δ)
    (offset : 2*δ+η=r*k) (within : η≤k) (large : 128*(k+1)^2<r) :
    Equivalence (Close rows (r+1)) ∧ ∀ u,
      let H := cluster rows (r+1) u
      let a := (rows u\H).card
      let f := (H\rows u).card
      H.card+a=r+1+f ∧ (∀ v∈H,(H\rows v).card=f) ∧
      ((a=0 ∧ f=k) ∨ (a=1 ∧ f+2=k ∧ η=k ∧
         ∀ x∈H\rows u, ∀ y∈H\rows u, x≠y → y∉rows x)) := by
  have smallOffset : η<r := by nlinarith
  obtain ⟨eq,shape⟩ := shell_index_rows size self sym defect offset smallOffset large
  refine ⟨eq,?_⟩
  intro u
  let H := cluster rows (r+1) u
  let a := (rows u\H).card
  let f := (H\rows u).card
  have mem : u∈H := mem_cluster.mpr (eq.refl u)
  obtain ⟨hb,same,identified,_⟩ := shape u
  change 2*a+f=k at identified
  have sharp := sharp_block sym self mem (size u) (a:=a) rfl same
  have su : missing rows (rows u)=2*δ := (rowLoss_eq_missing size u).symm.trans (defect u)
  change missing rows (rows u)+a*(a+f+1)+f*f≤r*(2*a+f)+(missing rows (H\rows u)+f) at sharp
  rw [su,identified,←offset] at sharp
  have diag := row_diagonal rows self (H\rows u)
  change missing rows (H\rows u)+f≤f*f at diag
  refine ⟨hb,same,?_⟩
  by_cases az : a=0
  · exact Or.inl ⟨az,show f=k by omega⟩
  · right
    have sub : 1≤a := by omega
    have forced : a=1 := by
      by_contra! lt
      have bound := Nat.mul_le_mul_right (a+f+1) (show 2≤a by omega)
      nlinarith
    have eta : η=k := by rw [forced] at sharp identified; omega
    have count : missing rows (H\rows u)+f=f*f := by rw [forced] at sharp identified; omega
    exact ⟨forced,show f+2=k by omega,eta,independent_of_max_missing self _ count⟩

end TriangleRegular
