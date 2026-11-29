import SpectrumCenters

/-! Rigidity of the offset 16 in the fifth triangle-deficit band. -/
namespace TriangleRegular
open Finset TriangleSpectrum
variable {V : Type*} [DecidableEq V]

/-- The common exterior degree is at most two. Cross edges to a single other
cluster have the same bound, even if the clusters have different sizes. -/
private theorem offset_upper {rows : V → Finset V}
    (sym : ∀ x y, y∈rows x ↔ x∈rows y)
    {u : V} {H : Finset V} {r a f : ℕ}
    (sized : (rows u).card = r+1) (tail : (rows u \ H).card = a)
    (holes : ∀ v∈H, (H \ rows v).card = f) (hu : u∈H)
    (exterior : ∀ y∈rows u\H, (H∩rows y).card ≤ 2) :
    r*(2*a+f)+f ≤ missing rows (rows u) + f*f + a*f + 2*(a*a) + 2*a := by
  let S := rows u
  let X := S∩H
  let Y := S\H
  let F := H\S
  have hs : X∪Y=S := by ext; simp only [X,Y,mem_union,mem_inter,mem_sdiff]; tauto
  have ht : X∪F=H := by ext; simp only [X,F,mem_union,mem_inter,mem_sdiff]; tauto
  have dy : Disjoint X Y := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2
  have df : Disjoint X F := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).1
  have bS := missing_union rows sym dy
  rw [hs] at bS
  have bH := missing_union rows sym df
  rw [ht] at bH
  have count : missing rows H = H.card*f := by
    unfold missing missBetween
    exact (sum_congr rfl holes).trans (by simp)
  have fs : F.card = f := holes u hu
  have ys : Y.card = a := tail
  have left : missBetween rows F X + missing rows F = f*f := by
    have part : missBetween rows F H = F.card*f := by
      calc
        _ = ∑ _v∈F, f := sum_congr rfl (fun v hv => holes v (mem_sdiff.mp hv).1)
        _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl
    rw [←ht,miss_union_right rows sym F df,fs] at part
    exact part
  have hx : X.card+a=r+1 := by
    rw [←tail,←sized]
    exact (card_union_of_disjoint dy).symm.trans (congrArg card hs)
  have hq : H.card+a=r+1+f := by simpa only [S,tail,sized,holes u hu] using class_balance H S
  have per (y : V) (hy : y∈Y) : X.card ≤ (X\rows y).card+2 := by
    have lim := (card_le_card (show X∩rows y ⊆ H∩rows y from fun _ hz =>
      mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).1).2,(mem_inter.mp hz).2⟩)).trans (exterior y hy)
    have e := card_sdiff_add_card_inter X (rows y)
    omega
  have low : a*X.card ≤ missBetween rows Y X + a*2 := by
    have temp := sum_le_sum per
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at temp
    change Y.card*X.card ≤ missBetween rows Y X+Y.card*2 at temp
    rw [ys] at temp
    exact temp
  have hx' := congrArg (·*a) hx
  have hq' := congrArg (·*f) hq
  change r*(2*a+f)+f ≤ missing rows S + f*f+a*f+2*(a*a)+2*a
  nlinarith only [bS,bH,count,left,hx',hq',low,Nat.zero_le (missing rows Y),Nat.zero_le (missing rows F)]

/-- Each neighborhood has exactly five holes and no exterior edges in its
high-overlap class. Each resulting class has r+6 vertices. -/
theorem offset_sixteen_rows [Fintype V] {rows : V → Finset V} {r δ : ℕ}
    (size : ∀ v, (rows v).card = r+1) (sym : ∀ x y, y∈rows x ↔ x∈rows y)
    (defect : ∀ v, rowLoss rows v=2*δ)
    (band : 2*δ+16=5*r) (large : 1200 ≤ r) :
    Equivalence (Close rows (r+1)) ∧ ∀ u,
      let H := cluster rows (r+1) u
      rows u ⊆ H ∧ (H\rows u).card=5 ∧ H.card=r+6 := by
  let T := 4*δ/(r+1)
  have tlim : T ≤ 10 := by
    apply Nat.div_le_of_le_mul
    omega
  have nr := Nat.mul_le_mul_left r (show 250≤r by omega)
  have small : 100*δ≤(r+1)*(r+1) := by nlinarith
  have tt := Nat.mul_le_mul tlim tlim
  have narrow : 3*T^2<r+1 := by nlinarith
  let H := cluster rows (r+1)
  let a (u : V) := (rows u\H u).card
  let f (u : V) := (H u\rows u).card
  have eq := close_equivalence (Nat.succ_pos r) size (fun v => (defect v).le) small
  have index (u : V) : 2*a u+f u=5 := by
    obtain ⟨_,ha,hf,hq,_,bu⟩ := class_counts size sym defect small narrow u
    have near := block_band (L:=3) (show T ≤ 4*3 by omega) (by decide) ha hf hq bu.1 bu.2
    change 2*δ ≤ r*(2*a u+f u)+128*3^2 ∧ r*(2*a u+f u) ≤ 2*δ+128*3^2 at near
    have step (x y : ℕ) (h : x<y) : r*x+r≤r*y := by
      simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left r (show x+1≤y by omega)
    rcases lt_trichotomy (2*a u+f u) 5 with hl | e | hr
    · have p := step _ _ hl
      omega
    · exact e
    · have p := step _ _ hr
      omega
  refine ⟨eq,?_⟩
  intro u
  obtain ⟨mem,_,_,hq,inside,_⟩ := class_counts size sym defect small narrow u
  have exterior (y : V) (hy : y∈rows u\H u) : (H u∩rows y).card≤2 := by
    have sub : H u∩rows y ⊆ rows y\H y := by
      intro z hz
      obtain ⟨hz1,hz2⟩ := mem_inter.mp hz
      refine mem_sdiff.mpr ⟨hz2,?_⟩
      intro h
      exact (mem_sdiff.mp hy).2 (mem_cluster.mpr (eq.trans (mem_cluster.mp hz1) (eq.symm (mem_cluster.mp h))))
    have b : (H u∩rows y).card ≤ a y := card_le_card sub
    have i := index y
    omega
  have h := offset_upper sym (H:=H u) (a:=a u) (f:=f u) (size u) rfl inside mem exterior
  have su : missing rows (rows u)=2*δ := (rowLoss_eq_missing size u).symm.trans (defect u)
  rw [su,index] at h
  have I := index u
  have az : a u=0 := by
    have opt : a u=0 ∨ (a u=1 ∧ f u=3) ∨ (a u=2 ∧ f u=1) := by omega
    rcases opt with e | ⟨ha,hf⟩ | ⟨ha,hf⟩
    · exact e
    · rw [ha,hf] at h
      omega
    · rw [ha,hf] at h
      omega
  change _ ∧ f u=5 ∧ (H u).card=r+6
  change (H u).card+a u=r+1+f u at hq
  exact ⟨sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp az),by omega,by omega⟩

theorem offset_sixteen_graph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r c : ℕ} (regular : IsTriangleRegular G r c)
    (band : 2*(r.choose 2-c)+16=5*r) (large : 1200≤r) :
    Equivalence (Close (closedRow G) (r+1)) ∧ ∀ u,
      let H := cluster (closedRow G) (r+1) u
      closedRow G u ⊆ H ∧ (H\closedRow G u).card=5 ∧ H.card=r+6 :=
  offset_sixteen_rows (regular_card G regular) (fun x y => closedRow_symm G y x)
    (regular_rowLoss G regular) band large
end TriangleRegular
