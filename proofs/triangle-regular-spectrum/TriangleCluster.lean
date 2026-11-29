import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Closed-neighborhood clusters in a triangle-regular graph with small deficit.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular
open Finset
variable {V : Type*} [DecidableEq V]

def rowLoss (rows : V → Finset V) (u : V) := ∑ x ∈ rows u, (rows x \ rows u).card
def Close (rows : V → Finset V) (s : ℕ) (u v : V) := s < 2*(rows u ∩ rows v).card

def cluster [Fintype V] (rows : V → Finset V) (s : ℕ) (u : V) := univ.filter (fun v => s<2*(rows u ∩ rows v).card)

@[simp] theorem mem_cluster [Fintype V] {rows : V → Finset V} {s : ℕ} {u v : V} :
    v∈cluster rows s u ↔ Close rows s u v := by
  classical simp [cluster,Close]

private theorem diff_triangle (A B C : Finset V) : (A \ C).card ≤ (A \ B).card+(B \ C).card := by
  have sub : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro x hx
    obtain ⟨ha,hc⟩ := mem_sdiff.mp hx
    by_cases hb : x∈B
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hb,hc⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hb⟩)
  exact (card_le_card sub).trans (card_union_le ..)

private theorem equal_diff (A B : Finset V) (h : A.card=B.card) : (A \ B).card=(B \ A).card := by
  have ab := card_sdiff_add_card_inter A B
  have ba := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at ba
  omega

theorem rowLoss_eq_missing {rows : V → Finset V} {s : ℕ} (size : ∀ v, (rows v).card=s) (u : V) :
    rowLoss rows u = ∑ x ∈ rows u, (rows u \ rows x).card := by
  apply sum_congr rfl
  intro x _
  exact equal_diff _ _ ((size x).trans (size u).symm)

theorem overlap_product {rows : V → Finset V} {s δ : ℕ} (size : ∀ v, (rows v).card=s)
    (loss : ∀ v, rowLoss rows v≤2*δ) (u v : V) :
    (rows u ∩ rows v).card * (rows u \ rows v).card ≤ 4*δ := by
  let I := rows u ∩ rows v
  have point (x : V) : (rows u \ rows v).card ≤ (rows x \ rows u).card+(rows x \ rows v).card := by
    simpa only [equal_diff (rows u) (rows x) ((size u).trans (size x).symm)] using
      diff_triangle (rows u) (rows x) (rows v)
  have bound (w : V) (hw : I ⊆ rows w) : (∑ x ∈ I, (rows x \ rows w).card) ≤ 2*δ :=
    (sum_le_sum_of_subset hw).trans (loss w)
  have h := sum_le_sum (s:=I) fun x _ => point x
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at h
  change I.card * (rows u \ rows v).card ≤ _ at h
  change I.card * (rows u \ rows v).card ≤ _
  have p := bound u inter_subset_left
  have q := bound v inter_subset_right
  omega

private theorem close_diff {rows : V → Finset V} {s δ : ℕ} (size : ∀ v, (rows v).card=s)
    (loss : ∀ v, rowLoss rows v≤2*δ) {u v : V} (close : Close rows s u v) :
    s*(rows u \ rows v).card ≤ 8*δ := by
  have h := overlap_product size loss u v
  have p := Nat.mul_le_mul_right (rows u \ rows v).card (Nat.le_of_lt close)
  rw [Nat.mul_assoc] at p
  omega

theorem close_equivalence {rows : V → Finset V} {s δ : ℕ} (hs : 0<s)
    (size : ∀ v, (rows v).card=s) (loss : ∀ v, rowLoss rows v≤2*δ) (small : 100*δ≤s*s) :
    Equivalence (Close rows s) where
  refl u := by simp [Close,size,hs]
  symm := fun {u v} h => by simpa [Close,inter_comm (rows u) (rows v)] using h
  trans := fun {u v w} h k => by
    have p := close_diff size loss h
    have q := close_diff size loss k
    have t := Nat.mul_le_mul_left s (diff_triangle (rows u) (rows v) (rows w))
    rw [Nat.mul_add] at t
    rw [Close]
    by_contra! bad
    have total := card_sdiff_add_card_inter (rows u) (rows w)
    rw [size] at total
    have big : s ≤ 2*(rows u \ rows w).card := by omega
    have a := Nat.mul_le_mul_left s big
    rw [show s*(2*(rows u \ rows w).card) = 2*(s*(rows u \ rows w).card) by ring] at a
    have pos : 0<s*s := Nat.mul_pos hs hs
    omega

theorem cluster_eq_of_mem [Fintype V] {rows : V → Finset V} {s : ℕ}
    (eq : Equivalence (Close rows s)) {u v : V} (hv : v∈cluster rows s u) :
    cluster rows s v = cluster rows s u := by
  ext x
  simp only [mem_cluster] at hv ⊢
  exact ⟨eq.trans hv,eq.trans (eq.symm hv)⟩

theorem cluster_tail [Fintype V] {rows : V → Finset V} {s δ : ℕ}
    (size : ∀ v, (rows v).card=s) (loss : ∀ v, rowLoss rows v≤2*δ) (u : V) :
    s*(rows u \ cluster rows s u).card ≤ 4*δ := by
  let T := rows u \ cluster rows s u
  have point (x) (hx : x∈T) : s ≤ 2*(rows x \ rows u).card := by
    have bad := (mem_sdiff.mp hx).2
    simp only [mem_cluster,Close,not_lt] at bad
    have sum := card_sdiff_add_card_inter (rows x) (rows u)
    rw [inter_comm (rows x),size] at sum
    omega
  have t := sum_le_sum (s:=T) point
  rw [sum_const,nsmul_eq_mul,←mul_sum] at t
  change T.card*s ≤ _ at t
  rw [mul_comm T.card] at t
  change s*T.card ≤ _
  have z := (sum_le_sum_of_subset (f:=fun x => (rows x \ rows u).card)
    (show T ⊆ rows u from sdiff_subset)).trans (loss u)
  omega

private theorem sum_inside (A B : Finset V) :
    (∑ x ∈ A, if x∈B then 1 else 0) = (A ∩ B).card := by
  rw [←sum_filter,filter_mem_eq_inter,sum_const]
  simp

theorem cluster_holes [Fintype V] {rows : V → Finset V} {s δ : ℕ}
    (symm : ∀ x y, x∈rows y ↔ y∈rows x) (loss : ∀ v, rowLoss rows v≤2*δ) (u : V) :
    s*(cluster rows s u \ rows u).card ≤ 4*δ := by
  let H := cluster rows s u \ rows u
  have point (x) (hx : x∈H) : s ≤ 2*(rows u ∩ rows x).card :=
    (mem_cluster.mp (mem_sdiff.mp hx).1).le
  have t := sum_le_sum (s:=H) point
  rw [sum_const,nsmul_eq_mul,←mul_sum] at t
  change H.card*s ≤ _ at t
  rw [mul_comm H.card] at t
  change s*H.card ≤ _
  have flip : (∑ x ∈ H, (rows u ∩ rows x).card) = ∑ y ∈ rows u, (H ∩ rows y).card := by
    simp_rw [←sum_inside]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro x _
    by_cases h : y∈rows x
    · simp [h,(symm y x).mp h]
    · simp [h,mt (symm y x).mpr h]
  have z : (∑ y ∈ rows u, (H ∩ rows y).card) ≤ rowLoss rows u := by
    apply sum_le_sum
    intro y _
    apply card_le_card
    intro x hx
    obtain ⟨hH,hy⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨hy,(mem_sdiff.mp hH).2⟩
  rw [flip] at t
  have bound := z.trans (loss u)
  omega

/-- Bounds local to a single cluster, including the number of its members
adjacent to a vertex outside it. The quotient uses natural-number division. -/
theorem cluster_local [Fintype V] {rows : V → Finset V} {s δ : ℕ} (hs : 0<s)
    (size : ∀ v, (rows v).card=s) (sym : ∀ x y, y∈rows x ↔ x∈rows y)
    (loss : ∀ v, rowLoss rows v≤2*δ) (small : 100*δ≤s*s) (u : V) :
    let H := cluster rows s u
    let A := 4*δ/s
    u∈H ∧ (rows u \ H).card ≤ A ∧ (H \ rows u).card ≤ A ∧
    (∀ x ∈ H, (H \ rows x).card ≤ A) ∧ (∀ y ∉ H, (H ∩ rows y).card ≤ A) := by
  let H := cluster rows s u
  let A := 4*δ/s
  have eq := close_equivalence hs size loss small
  have tails (x : V) : (rows x \ cluster rows s x).card ≤ A := by
    apply (Nat.le_div_iff_mul_le hs).mpr
    simpa only [Nat.mul_comm _ s] using cluster_tail size loss x
  have holes (x : V) : (cluster rows s x \ rows x).card ≤ A := by
    apply (Nat.le_div_iff_mul_le hs).mpr
    simpa only [Nat.mul_comm _ s] using cluster_holes (fun x y => sym y x) loss x
  refine ⟨mem_cluster.mpr (eq.refl u),tails u,holes u,?_,?_⟩
  · intro x hx
    exact (cluster_eq_of_mem eq hx) ▸ holes x
  · intro y hy
    apply le_trans _ (tails y)
    apply card_le_card
    intro z hz
    obtain ⟨hz,hzy⟩ := mem_inter.mp hz
    refine mem_sdiff.mpr ⟨hzy,?_⟩
    intro mem
    exact hy (mem_cluster.mpr (eq.trans (mem_cluster.mp hz) (eq.symm (mem_cluster.mp mem))))

#print axioms cluster_local
end TriangleRegular
