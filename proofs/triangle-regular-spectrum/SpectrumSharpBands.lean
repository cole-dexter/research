import SpectrumCenters

/-! Exact quadratic envelopes when the graph degree separates successive bands.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/

namespace TriangleRegular
open Finset TriangleSpectrum
variable {V : Type*} [DecidableEq V]

private theorem crossLower {rows : V → Finset V} {X Y : Finset V} {x : ℕ}
    (bound : ∀ y∈Y, 2*(X∩rows y).card ≤ x) :
    Y.card*(2*X.card) ≤ 2*missBetween rows Y X + Y.card*x := by
  have per (y : V) (hy : y∈Y) : 2*X.card ≤ 2*(X\rows y).card+x := by
    have eq := card_sdiff_add_card_inter X (rows y)
    have lt := bound y hy
    omega
  have total := sum_le_sum per
  simpa [missBetween,sum_add_distrib,mul_sum] using total

/-- If every exterior vertex has at most half the band index in neighbors in
the block, its upper deficit error is bounded by x(x-1). -/
private theorem upper_error {rows : V → Finset V} (sym : ∀ x y, y∈rows x ↔ x∈rows y)
    {u : V} {H : Finset V} (hu : u∈H) {r a f : ℕ}
    (sized : (rows u).card=r+1) (tail : (rows u \ H).card=a)
    (holes : ∀ v∈H, (H \ rows v).card=f)
    (exterior : ∀ y∈rows u\H, 2*(H∩rows y).card ≤ 2*a+f) :
    r*(2*a+f)+(2*a+f) ≤ missing rows (rows u)+(2*a+f)^2 := by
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
  have hx : X.card+a=r+1 := by
    rw [←tail,←sized]
    exact (card_union_of_disjoint dy).symm.trans (congrArg card ex)
  have hq : H.card+a=r+1+f := by simpa only [S,tail,sized,holes u hu] using class_balance H S
  have lower := crossLower (rows:=rows) (X:=X) (Y:=Y) (x:=2*a+f) (by
    intro y hy
    apply le_trans _ (exterior y hy)
    exact Nat.mul_le_mul_left _ (card_le_card (show X ∩ rows y ⊆ H ∩ rows y from fun _ hz =>
      mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).1).2,(mem_inter.mp hz).2⟩)))
  rw [ys] at lower
  have hx' := congrArg (· * a) hx
  have hq' := congrArg (· * f) hq
  change r*(2*a+f)+(2*a+f) ≤ missing rows S+(2*a+f)^2
  nlinarith only [hS,hH,eH,eF,hx',hq',lower,Nat.zero_le (a*f),
    Nat.zero_le (missing rows F),Nat.zero_le (missing rows Y)]

/-- In the thin regime, all cluster indices are the same and the two sharp
endpoints differ by x(x-1) in the doubled deficit. -/
theorem sharp_row_bands [Fintype V] [Nonempty V] {rows : V → Finset V}
    {r δ : ℕ} (size : ∀ v, (rows v).card=r+1) (self : ∀ v, v∈rows v)
    (sym : ∀ x y, y∈rows x ↔ x∈rows y) (defect : ∀ v, rowLoss rows v=2*δ)
    (thin : 128*(1+δ/r)^2<r) :
    ∃ x : ℕ, 2*δ ≤ r*x ∧ r*x ≤ 2*δ+x*(x-1) ∧ r*x ≤ 2*δ+128*(1+δ/r)^2 := by
  let L := 1+δ/r
  let T := 4*δ/(r+1)
  have pos : 1≤L := Nat.le_add_right _ _
  have hr : 0<r := by omega
  have high : δ<r*L := by
    have hm := Nat.mod_lt δ hr
    have hd := Nat.mod_add_div δ r
    dsimp [L]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have smallT : T≤4*L := Nat.div_le_of_le_mul (by nlinarith)
  have LL := Nat.mul_le_mul_left L pos
  have TT := Nat.mul_le_mul smallT smallT
  change 128*L^2<r at thin
  have rb : 100*L≤r := by nlinarith
  have rb' := Nat.mul_le_mul_left r rb
  have small : 100*δ≤(r+1)*(r+1) := by nlinarith
  have narrow : 3*T^2<r+1 := by nlinarith
  let H := cluster rows (r+1)
  let a (u : V) := (rows u \ H u).card
  let f (u : V) := (H u \ rows u).card
  let idx (u : V) := 2*a u + f u
  have su (u : V) : missing rows (rows u)=2*δ := (rowLoss_eq_missing size u).symm.trans (defect u)
  have geo (u : V) : 2*δ ≤ r*idx u ∧ r*idx u ≤ 2*δ+128*L^2 := by
    obtain ⟨mem,tail,holes,hb,same,bu⟩ := class_counts size sym defect small narrow u
    have sharp := sharp_block sym self mem (size u) (a:=a u) rfl same
    have diag := row_diagonal rows self (H u\rows u)
    change missing rows (rows u)+a u*(a u+f u+1)+f u*f u ≤
      r*idx u+(missing rows (H u\rows u)+f u) at sharp
    change missing rows (H u\rows u)+f u ≤ f u*f u at diag
    exact ⟨by have eq := su u; omega,(block_band smallT pos tail holes hb bu.1 bu.2).2⟩
  have common (u v : V) : idx u=idx v := by
    have gu := geo u
    have gv := geo v
    have step (x y : ℕ) (lt : x<y) : r*x+r≤r*y := by
      simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left r (show x+1≤y by omega)
    rcases lt_trichotomy (idx u) (idx v) with h | h | h
    · have := step _ _ h
      omega
    · exact h
    · have := step _ _ h
      omega
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  obtain ⟨mem,_,_,_,same,_⟩ := class_counts size sym defect small narrow u
  have eqv := close_equivalence (Nat.succ_pos r) size (fun v => (defect v).le) small
  have extBound (y : V) (hy : y∈rows u\H u) : 2*(H u ∩ rows y).card ≤ idx u := by
    have hnot := (mem_sdiff.mp hy).2
    have subset : H u ∩ rows y ⊆ rows y\H y := by
      intro z hz
      obtain ⟨hu,hz'⟩ := mem_inter.mp hz
      apply mem_sdiff.mpr ⟨hz',?_⟩
      intro h
      exact hnot (mem_cluster.mpr (eqv.trans (mem_cluster.mp hu) (eqv.symm (mem_cluster.mp h))))
    have h : (H u ∩ rows y).card ≤ a y := card_le_card subset
    rw [←common y u]
    dsimp [idx]
    omega
  have low := upper_error sym mem (size u) (a:=a u) rfl same extBound
  change r*idx u + idx u ≤ missing rows (rows u) + (idx u)^2 at low
  rw [su] at low
  refine ⟨idx u,(geo u).1,?_,(geo u).2⟩
  cases he : idx u with
  | zero => simp
  | succ i => rw [he] at low; simp only [Nat.add_one_sub_one]; nlinarith

theorem sharp_graph_bands [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r c : ℕ} (reg : IsTriangleRegular G r c)
    (thin : 128*(1+(r.choose 2-c)/r)^2<r) :
    let δ := r.choose 2-c
    ∃ x : ℕ, 2*δ ≤ r*x ∧ r*x ≤ 2*δ+x*(x-1) ∧ r*x ≤ 2*δ+128*(1+δ/r)^2 :=
  sharp_row_bands (regular_card G reg) (fun v => mem_insert_self v _)
    (fun x y => closedRow_symm G y x) (regular_rowLoss G reg) thin

end TriangleRegular
