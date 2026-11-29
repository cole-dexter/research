import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! Ordered nonedge counts across a neighborhood and its cluster.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular
open Finset
variable {V : Type*} [DecidableEq V]

def missBetween (rows : V → Finset V) (X Y : Finset V) :=
  ∑ x ∈ X, (Y \ rows x).card

def missing (rows : V → Finset V) (U : Finset V) := missBetween rows U U

theorem miss_symm (rows : V → Finset V) (sym : ∀ x y, y ∈ rows x ↔ x ∈ rows y)
    (X Y : Finset V) : missBetween rows X Y = missBetween rows Y X := by
  unfold missBetween
  have entry (S T : Finset V) : (S \ T).card = ∑ y ∈ S, if y ∈ T then 0 else 1 := by
    have e : S \ T = S.filter fun y => y ∉ T := by ext; simp
    rw [e,Finset.card_eq_sum_ones,Finset.sum_filter]
    simp
  simp only [entry]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
    by_cases h : y∈rows x
    · simp [h,(sym x y).mp h]
    · have h' : x∉rows y := fun p => h ((sym x y).mpr p)
      rw [if_neg h,if_neg h']

theorem miss_union_left (rows : V → Finset V) {X Y : Finset V} (W : Finset V)
    (d : Disjoint X Y) :
    missBetween rows (X ∪ Y) W = missBetween rows X W + missBetween rows Y W :=
  sum_union d

theorem miss_union_right (rows : V → Finset V)
    (sym : ∀ x y, y ∈ rows x ↔ x ∈ rows y) {X Y : Finset V} (W : Finset V) (d : Disjoint X Y) :
    missBetween rows W (X∪Y) = missBetween rows W X + missBetween rows W Y := by
  rw [miss_symm rows sym W,miss_union_left rows W d,miss_symm rows sym X W,miss_symm rows sym Y W]

theorem missing_union (rows : V → Finset V)
    (sym : ∀ x y, y ∈ rows x ↔ x ∈ rows y) {X Y : Finset V} (d : Disjoint X Y) :
    missing rows (X∪Y) = missing rows X + 2 * missBetween rows Y X + missing rows Y := by
  unfold missing
  rw [miss_union_left rows _ d,miss_union_right rows sym X d,miss_union_right rows sym Y d,
    miss_symm rows sym X Y]
  omega

theorem miss_le (rows : V → Finset V) (X Y : Finset V) (k : ℕ)
    (h : ∀ x ∈ X, (Y \ rows x).card ≤ k) : missBetween rows X Y ≤ X.card*k := by
  unfold missBetween
  exact (sum_le_sum h).trans_eq (by simp)

private theorem miss_lower (rows : V → Finset V) (X Y : Finset V) (k : ℕ)
    (h : ∀ x ∈ X, (Y ∩ rows x).card ≤ k) :
    X.card*Y.card ≤ missBetween rows X Y + X.card*k := by
  have per : ∀ x∈X, Y.card ≤ (Y \ rows x).card + k := by
    intro x hx
    have e := card_sdiff_add_card_inter Y (rows x)
    have bound := h x hx
    omega
  have total := sum_le_sum per
  simpa [missBetween,sum_add_distrib] using total

/-- Relative to a cluster H, let a count the vertices of S outside H and
f the omitted vertices of H. The outside neighbor counts are all at most A.
The ordered nonedge count in S lies within 6 A² below that in H plus 2 |S| a. -/
theorem block_error (rows : V → Finset V) (sym : ∀ x y, y ∈ rows x ↔ x ∈ rows y)
    (S H : Finset V) (A : ℕ) (ha : (S\H).card ≤ A) (hf : (H\S).card ≤ A)
    (holes : ∀ x ∈ H, (H\rows x).card ≤ A)
    (outside : ∀ y ∈ S\H, (H ∩ rows y).card ≤ A) :
    missing rows S ≤ missing rows H + 2*S.card*(S\H).card ∧
    missing rows H + 2*S.card*(S\H).card ≤ missing rows S + 6*A^2 := by
  let X := S ∩ H
  let Y := S \ H
  let Z := H \ S
  have ex : X ∪ Y = S := by ext; simp only [X,Y,mem_union,mem_inter,mem_sdiff]; tauto
  have eh : X ∪ Z = H := by ext; simp only [X,Z,mem_union,mem_inter,mem_sdiff]; tauto
  have dy : Disjoint X Y := disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2)
  have dz : Disjoint X Z := disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).1)
  have hs := missing_union rows sym dy
  rw [ex] at hs
  have hh := missing_union rows sym dz
  rw [eh] at hh
  have sx : X.card+Y.card = S.card := (card_union_of_disjoint dy).symm.trans (congrArg card ex)
  have hy := miss_le rows Y X X.card (fun _ _ => card_le_card sdiff_subset)
  have yy := miss_le rows Y Y Y.card (fun _ _ => card_le_card sdiff_subset)
  have hy' := miss_lower rows Y X A (fun y hy => le_trans (card_le_card
    (show X ∩ rows y ⊆ H ∩ rows y from fun _ hu => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hu).1).2,(mem_inter.mp hu).2⟩)) (outside y hy))
  have hzH := miss_le rows Z H A fun z hz => holes z (mem_sdiff.mp hz).1
  rw [←eh,miss_union_right rows sym Z dz] at hzH
  change missBetween rows Z X + missing rows Z ≤ Z.card*A at hzH
  have ay : Y.card ≤ A := ha
  have az : Z.card ≤ A := hf
  have yA := Nat.mul_le_mul_right A ay
  have zA := Nat.mul_le_mul_right A az
  have y2 := Nat.mul_le_mul ay ay
  change missing rows S ≤ missing rows H + 2*S.card*Y.card ∧ _
  constructor
  · rw [←sx]
    change missing rows Y ≤ Y.card*Y.card at yy
    nlinarith only [hs,hh,hy,yy,Nat.zero_le (Y.card*Y.card),Nat.zero_le (missBetween rows Z X),Nat.zero_le (missing rows Z)]
  · change missing rows H + 2*S.card*Y.card ≤ missing rows S + 6*A^2
    rw [←sx]
    nlinarith only [hs,hh,hy',hzH,yA,zA,y2,Nat.zero_le (missing rows Y),Nat.zero_le (missing rows Z)]

end TriangleRegular
