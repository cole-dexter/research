import SpectrumClassData
import TriangleCluster
import TriangleGraph

/-! At an exact deficit-band center, each cluster has no outside neighbors.
The missing vertices in a neighborhood are mutually nonadjacent. -/
namespace TriangleRegular

open Finset TriangleSpectrum
variable {V : Type*} [DecidableEq V]

private theorem row_missing_budget (rows : V → Finset V) (U : Finset V) :
    missing rows U + ∑ x ∈ U, (U ∩ rows x).card = U.card*U.card := by
  unfold missing missBetween
  rw [← Finset.sum_add_distrib]
  exact (sum_congr rfl (fun x _ => card_sdiff_add_card_inter U (rows x))).trans (by simp)

theorem row_diagonal (rows : V → Finset V) (self : ∀ x, x ∈ rows x) (U : Finset V) :
    missing rows U + U.card ≤ U.card*U.card := by
  have h : ∀ x ∈ U, 1 ≤ (U ∩ rows x).card :=
    fun x hx => card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,self x⟩⟩
  have lower := sum_le_sum h
  simp only [sum_const, Nat.nsmul_eq_mul, mul_one] at lower
  have eq := row_missing_budget rows U
  omega

private theorem row_diagonal_eq (rows : V → Finset V) (self : ∀ x, x ∈ rows x) (U : Finset V)
    (full : missing rows U + U.card = U.card*U.card) :
    ∀ x∈U, ∀ y∈U, x≠y → y∉rows x := by
  have h (x : V) (hx : x∈U) : 1 ≤ (U ∩ rows x).card :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,self x⟩⟩
  have eq : ∑ _x ∈ U, (1:ℕ) = ∑ x ∈ U, (U ∩ rows x).card := by
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one]
    have e := row_missing_budget rows U
    omega
  intro x hx y hy ne hadj
  have one : (1:ℕ) = (U ∩ rows x).card := (sum_eq_sum_iff_of_le h).mp eq x hx
  exact ne ((Finset.card_le_one.mp one.symm.le) x (mem_inter.mpr ⟨hx,self x⟩)
    y (mem_inter.mpr ⟨hy,hadj⟩))

private theorem misses_with_center (rows : V → Finset V) (sym : ∀ x y, y∈rows x ↔ x∈rows y)
    {X Y : Finset V} {u : V} (center : u∈X) (neighbors : Y ⊆ rows u) :
    missBetween rows Y X + Y.card ≤ Y.card*X.card := by
  have h (x : V) (hx : x∈Y) : (X \ rows x).card+1 ≤ X.card := by
    have hh : 0 < (X∩rows x).card := card_pos.mpr ⟨u,mem_inter.mpr ⟨center,(sym _ _).mp (neighbors hx)⟩⟩
    have e := card_sdiff_add_card_inter X (rows x)
    omega
  have sum := sum_le_sum h
  simpa [missBetween,sum_add_distrib] using sum

/-- The term on the left accounts for all exterior neighbors. The remaining
slack on an exact center counts adjacencies amongst omitted block vertices. -/
theorem sharp_block {rows : V → Finset V} (sym : ∀ x y, y∈rows x ↔ x∈rows y)
    (self : ∀ x, x∈rows x) {u : V} {H : Finset V} (hu : u∈H)
    {r a f : ℕ} (sized : (rows u).card=r+1) (tail : (rows u \ H).card=a)
    (holes : ∀ v∈H, (H \ rows v).card=f) :
    missing rows (rows u) + a*(a+f+1) + f*f ≤
      r*(2*a+f) + (missing rows (H \ rows u)+f) := by
  let S := rows u
  let X := S∩H
  let Y := S\H
  let F := H\S
  have ex : X∪Y=S := by ext; simp only [X,Y,mem_union,mem_inter,mem_sdiff]; tauto
  have eh : X∪F=H := by ext; simp only [X,F,mem_union,mem_inter,mem_sdiff]; tauto
  have dy : Disjoint X Y := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2
  have df : Disjoint X F := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).1
  have hS := missing_union rows sym dy
  rw [ex] at hS
  have hH := missing_union rows sym df
  rw [eh] at hH
  have eH : missing rows H = H.card*f := by
    unfold missing missBetween
    exact (sum_congr rfl holes).trans (by simp)
  have fs : F.card=f := holes u hu
  have ys : Y.card=a := tail
  have eF : missBetween rows F X + missing rows F = f*f := by
    have hp (v : V) (hv : v∈F) : (H\rows v).card=f := holes v (mem_sdiff.mp hv).1
    have right : missBetween rows F H = F.card*f := (sum_congr rfl hp).trans (by simp)
    rw [←eh,miss_union_right rows sym F df,fs] at right
    exact right
  have hx : X.card+a = r+1 := by
    rw [←tail,←sized]
    exact (card_union_of_disjoint dy).symm.trans (congrArg card ex)
  have hq := class_balance H S
  have hq' : H.card+a=r+1+f := by simpa only [S,tail,sized,holes u hu] using hq
  have cen : u∈X := mem_inter.mpr ⟨self u,hu⟩
  have outY := misses_with_center rows sym cen (show Y⊆rows u from sdiff_subset)
  have YY := row_diagonal rows self Y
  rw [ys] at outY YY
  change missing rows S+a*(a+f+1)+f*f ≤ r*(2*a+f)+(missing rows F+f)
  have hx' := congrArg (· * a) hx
  have hq'' := congrArg (· * f) hq'
  nlinarith only [hS,hH,eH,eF,hx',hq'',outY,YY]

theorem class_counts [Fintype V] {rows : V → Finset V} {r δ : ℕ}
    (size : ∀ v, (rows v).card=r+1) (sym : ∀ x y, y∈rows x ↔ x∈rows y)
    (defect : ∀ v, rowLoss rows v=2*δ) (small : 100*δ≤(r+1)*(r+1))
    (narrow : 3*(4*δ/(r+1))^2<r+1) (u : V) :
    let H := cluster rows (r+1) u
    let a := (rows u\H).card
    let f := (H\rows u).card
    let T := 4*δ/(r+1)
    u∈H ∧ a≤T ∧ f≤T ∧ H.card+a=r+1+f ∧
    (∀ v∈H, (H\rows v).card=f) ∧
    2*δ≤H.card*f+2*(r+1)*a ∧ H.card*f+2*(r+1)*a≤2*δ+6*T^2 := by
  let T := 4*δ/(r+1)
  have loss (v : V) := (defect v).le
  have eq := close_equivalence (Nat.succ_pos r) size loss small
  let H := cluster rows (r+1) u
  let a := (rows u\H).card
  let f := (H\rows u).card
  obtain ⟨mem,tail,holes,_,_⟩ := cluster_local (Nat.succ_pos r) size sym loss small u
  have errors (v : V) (hv : v ∈ H) :
      2*δ ≤ missing rows H + 2*(r+1)*(rows v\H).card ∧
      missing rows H + 2*(r+1)*(rows v\H).card ≤ 2*δ+6*T^2 := by
    have ident : cluster rows (r+1) v = H := cluster_eq_of_mem eq hv
    have loc := cluster_local (Nat.succ_pos r) size sym loss small v
    dsimp only at loc
    rw [ident] at loc
    obtain ⟨_,aa,ff,ins,outs⟩ := loc
    have b := block_error rows sym (rows v) H _ aa ff ins (fun y hy => outs y (mem_sdiff.mp hy).2)
    have mism : missing rows (rows v)=2*δ := (rowLoss_eq_missing size v).symm.trans (defect v)
    simpa only [size,mism] using b
  have constantA (v : V) (hv : v∈H) : (rows v\H).card=a :=
    constant_of_close narrow (errors v hv).1 (errors v hv).2 (errors u mem).1 (errors u mem).2
  have hb (v : V) := class_balance H (rows v)
  simp only [size] at hb
  have same (v : V) (hv : v∈H) : (H\rows v).card=f := by
    have ha := constantA v hv
    have eu := hb u
    have ev := hb v
    change _ = (H\rows u).card
    change (rows v\H).card = (rows u\H).card at ha
    omega
  have counted : missing rows H = H.card*f := by
    unfold missing missBetween
    exact (sum_congr rfl same).trans (by simp)
  have bu := errors u mem
  rw [counted] at bu
  exact ⟨mem,tail,holes,hb u,same,bu⟩

/-- At an exact band center of sufficiently large degree, each row lies wholly
in its class. Its k omitted class vertices are pairwise nonadjacent. -/
theorem center_rows [Fintype V] {rows : V → Finset V} {r δ k : ℕ}
    (size : ∀ v, (rows v).card=r+1) (self : ∀ v, v∈rows v)
    (sym : ∀ x y, y∈rows x ↔ x∈rows y) (defect : ∀ v, rowLoss rows v=2*δ)
    (center : 2*δ=r*k) (large : 128*(k+1)^2<r) :
    Equivalence (Close rows (r+1)) ∧ ∀ u,
      let H := cluster rows (r+1) u
      rows u ⊆ H ∧ (H \ rows u).card=k ∧
        ∀ x∈H \ rows u, ∀ y∈H\rows u, x≠y → y∉rows x := by
  let T := 4*δ/(r+1)
  have rt : 50*k ≤ r := by nlinarith
  have pr := Nat.mul_le_mul_left r rt
  have small : 100*δ ≤ (r+1)*(r+1) := by nlinarith
  have ts : T ≤ 2*k := by
    apply Nat.div_le_of_le_mul
    nlinarith
  have tt := Nat.mul_le_mul ts ts
  have narrow : 3*T^2 < r+1 := by nlinarith
  have loss (v : V) := (defect v).le
  have eq := close_equivalence (Nat.succ_pos r) size loss small
  refine ⟨eq,?_⟩
  intro u
  let H := cluster rows (r+1) u
  let a := (rows u\H).card
  let f := (H\rows u).card
  obtain ⟨mem,tail,holes,hb,same,bu⟩ := class_counts size sym defect small narrow u
  have su : missing rows (rows u)=2*δ := (rowLoss_eq_missing size u).symm.trans (defect u)
  have lim : T ≤ 4*(k+1) := by omega
  have near := block_band (r:=r) (δ:=δ) (T:=T) (L:=k+1) (a:=a) (f:=f) (q:=H.card)
    lim (Nat.succ_le_succ (Nat.zero_le k)) tail holes hb bu.1 bu.2
  have identified : 2*a+f=k := by
    have step (x y : ℕ) (h : x<y) : r*x + r ≤ r*y := by
      simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left r (show x+1≤y by omega)
    rcases lt_trichotomy (2*a+f) k with hl | h | hr
    · have := step _ _ hl
      omega
    · exact h
    · have := step _ _ hr
      omega
  have sharp := sharp_block sym self mem (size u) (a:=a) rfl same
  rw [su,identified,←center] at sharp
  change 2*δ+a*(a+f+1)+f*f ≤ 2*δ+(missing rows (H\rows u)+f) at sharp
  have diag := row_diagonal rows self (H\rows u)
  change missing rows (H\rows u)+f ≤ f*f at diag
  have az : a=0 := by nlinarith [Nat.zero_le (a*a),Nat.zero_le (a*f)]
  have feq : f=k := by omega
  have equality : missing rows (H\rows u)+f = f*f := by rw [az] at sharp; omega
  have empty : rows u\H = ∅ := card_eq_zero.mp az
  exact ⟨sdiff_eq_empty_iff_subset.mp empty,feq,row_diagonal_eq rows self _ equality⟩

/-- The graph form of the exact-center conclusion, expressed with closed
neighborhoods and the equivalence classes defined by their overlap. -/
theorem center_row_structure [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r c k : ℕ} (regular : IsTriangleRegular G r c)
    (center : 2*(r.choose 2 - c) = r*k) (large : 128*(k+1)^2<r) :
    Equivalence (Close (closedRow G) (r+1)) ∧ ∀ u,
      let H := cluster (closedRow G) (r+1) u
      closedRow G u ⊆ H ∧ (H \ closedRow G u).card=k ∧
      ∀ x∈H \ closedRow G u, ∀ y∈H\closedRow G u, x≠y → y∉closedRow G x := by
  apply center_rows (δ:=r.choose 2-c) _ _ _ _ center large
  · exact fun v => (card_closedRow G v).trans (congrArg (·+1) (regular.degree_eq v))
  · exact fun v => mem_insert_self _ _
  · exact fun x y => closedRow_symm G y x
  · exact regular_rowLoss G regular

/-- All finite triangle-regular graphs lie in the one-sided bands. The upper
endpoint is the first multiple of the degree at or above twice the deficit,
or another multiple with at most the displayed excess. -/
theorem one_sided_graph_bands [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r c : ℕ}
    (regular : IsTriangleRegular G r c) (hr : 0<r) :
    let δ := r.choose 2 - c
    ∃ x : ℕ, 2*δ ≤ r*x ∧ r*x ≤ 2*δ + 128*(1+δ/r)^2 := by
  let δ := r.choose 2 - c
  let L := 1+δ/r
  change ∃ x : ℕ, 2*δ ≤ r*x ∧ r*x ≤ 2*δ + 128*L^2
  by_cases far : r ≤ 100*L^2
  · let x := 2*δ/r
    have div := Nat.mod_add_div (2*δ) r
    have rem := Nat.mod_lt (2*δ) hr
    change 2*δ%r+r*x=2*δ at div
    by_cases h : 2*δ=r*x
    · exact ⟨x,h.le,by omega⟩
    · refine ⟨x+1,?_,?_⟩ <;> rw [Nat.mul_add,Nat.mul_one] <;> omega
  · let T := 4*δ/(r+1)
    have pos : 1≤L := Nat.le_add_right _ _
    have high : δ<r*L := by
      have hm := Nat.mod_lt δ hr
      have hd := Nat.mod_add_div δ r
      dsimp [L]
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have smallT : T≤4*L := Nat.div_le_of_le_mul (by nlinarith)
    have LL := Nat.mul_le_mul_left L pos
    have TT := Nat.mul_le_mul smallT smallT
    have rb : 100*L≤r := by nlinarith
    have rb' := Nat.mul_le_mul_left r rb
    have small : 100*δ≤(r+1)*(r+1) := by nlinarith
    have narrow : 3*T^2<r+1 := by nlinarith
    obtain ⟨u⟩ := (inferInstance : Nonempty V)
    let rows := closedRow G
    let H := cluster rows (r+1) u
    let a := (rows u\H).card
    let f := (H\rows u).card
    have size := regular_card G regular
    have sym (x y : V) := closedRow_symm G y x
    have defect := regular_rowLoss G regular
    obtain ⟨mem,tail,holes,hb,same,bu⟩ := class_counts size sym defect small narrow u
    have sharp := sharp_block sym (fun v => mem_insert_self v _) mem (size u) (a:=a) rfl same
    have su : missing rows (rows u)=2*δ := (rowLoss_eq_missing size u).symm.trans (defect u)
    have diag := row_diagonal rows (fun v => mem_insert_self v _) (H\rows u)
    change missing rows (rows u)+a*(a+f+1)+f*f ≤ r*(2*a+f)+(missing rows (H\rows u)+f) at sharp
    change missing rows (H\rows u)+f ≤ f*f at diag
    have aa := block_band smallT pos tail holes hb bu.1 bu.2
    exact ⟨2*a+f,by omega,aa.2⟩

end TriangleRegular
