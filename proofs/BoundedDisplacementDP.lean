import BoundedDisplacementWalks
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.

namespace BoundedDisplacement

/-- One letter corresponds to a position in the band of the new row. -/
abbrev Letter (k : ℕ) := Fin (2*k+1)

def nextRowState (s : ℕ) {k : ℕ} (a : Letter k) := (s ||| 2^a.val) >>> 1

def mayTake (k s : ℕ) (a : Letter k) : Bool :=
  (a.val != k) && !(s.testBit a.val) && (s ||| 2^a.val).testBit 0

abbrev LegalLetters (k s : ℕ) := {a : Letter k // mayTake k s a = true}

/-- Count labeled transfers using ordinary natural-number addition.
A row consumes a legal letter, then continues from its updated mask. -/
def transferCount (k target : ℕ) : ℕ → ℕ → ℕ
  | 0, s => if s = target then 1 else 0
  | n+1, s => ∑ a : LegalLetters k s, transferCount k target n (nextRowState s a.val)

def scanFrom (start : ℕ) (offset : ℕ → ℕ) : ℕ → ℕ
  | 0 => start
  | i+1 => (scanFrom start offset i ||| 2^(offset i)) >>> 1

def WalkFrom {n k : ℕ} (s target : ℕ) (w : Offsets n k) : Prop :=
  (∀ i : Fin n, mayTake k (scanFrom s (offsetAt w) i.val) (w i) = true) ∧
  scanFrom s (offsetAt w) n = target

private theorem cons_offset_zero {n k} (a : Letter k) (w : Offsets n k) :
    offsetAt (Fin.cons a w) 0 = a.val := by simp [offsetAt]

private theorem cons_offset_succ {n k} (a : Letter k) (w : Offsets n k) (t : ℕ) :
    offsetAt (Fin.cons a w) (t+1) = offsetAt w t := by
  by_cases h : t<n
  · have h' : t+1<n+1 := by omega
    simp only [offsetAt, dif_pos h', dif_pos h]
    change (Fin.cons (α := fun _ : Fin (n+1) => Letter k) a w (Fin.succ (⟨t,h⟩ : Fin n))).val = _
    rw [Fin.cons_succ]
  · have h' : ¬ t+1<n+1 := by omega
    simp [offsetAt,h,h']

private theorem cons_scan {n k} (s : ℕ) (t : ℕ) (a : Letter k) (w : Offsets n k) :
    scanFrom s (offsetAt (Fin.cons a w)) (t+1) =
      scanFrom (nextRowState s a) (offsetAt w) t := by
  induction t with
  | zero => simp [scanFrom,cons_offset_zero,nextRowState]
  | succ i ih =>
    change (scanFrom s (offsetAt (Fin.cons a w)) (i+1) ||| 2^(offsetAt (Fin.cons a w) (i+1))) >>> 1 = _
    rw [ih,cons_offset_succ]
    rfl

private theorem walkFrom_cons {n k} (s target : ℕ) (a : Letter k) (w : Offsets n k) :
    WalkFrom s target (Fin.cons a w) ↔
      mayTake k s a = true ∧ WalkFrom (nextRowState s a) target w := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · simpa [scanFrom] using h.1 0
    · intro i
      simpa only [Fin.val_succ,Fin.cons_succ,cons_scan] using h.1 i.succ
    · simpa only [cons_scan] using h.2
  · rintro ⟨h,ht,hl⟩
    refine ⟨?_,by simpa only [cons_scan] using hl⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [scanFrom] using h
    · simpa only [Fin.val_succ,Fin.cons_succ,cons_scan] using ht j

/-- Decompose a length-(n+1) walk into a legal first letter and a suffix. -/
private def firstLetterEquiv (n k s target : ℕ) :
    {w : Offsets (n+1) k // WalkFrom s target w} ≃
      Σ a : LegalLetters k s, {w : Offsets n k // WalkFrom (nextRowState s a.val) target w} where
  toFun w := by
    have h : WalkFrom s target (Fin.cons (w.val 0) (Fin.tail w.val)) := by
      rw [Fin.cons_self_tail]; exact w.property
    have parts := (walkFrom_cons s target _ _).mp h
    exact ⟨⟨w.val 0,parts.1⟩,Fin.tail w.val,parts.2⟩
  invFun p := ⟨Fin.cons p.1.val p.2.val,(walkFrom_cons _ _ _ _).mpr ⟨p.1.property,p.2.property⟩⟩
  left_inv w := Subtype.ext (Fin.cons_self_tail _)
  right_inv := by
    rintro ⟨⟨a,ha⟩,⟨w,hw⟩⟩
    simp [Fin.tail_cons]
    rfl

private theorem zero_walk_card (k s target : ℕ) :
    Nat.card {w : Offsets 0 k // WalkFrom s target w} = if s = target then 1 else 0 := by
  classical
  by_cases same : s=target
  · subst target
    have : Nonempty {w : Offsets 0 k // WalkFrom s s w} :=
      ⟨⟨Fin.elim0, fun i => Fin.elim0 i, rfl⟩⟩
    rw [if_pos (rfl : s=s)]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,this⟩
  · simp only [if_neg same]
    have : IsEmpty {w : Offsets 0 k // WalkFrom s target w} :=
      ⟨fun w => same w.property.2⟩
    exact Nat.card_of_isEmpty

theorem transferCount_eq_walkFrom_card (n k s target : ℕ) :
    transferCount k target n s =
      Nat.card {w : Offsets n k // WalkFrom s target w} := by
  induction n generalizing s with
  | zero => exact (zero_walk_card k s target).symm
  | succ n ih =>
    rw [Nat.card_congr (firstLetterEquiv n k s target),Nat.card_sigma]
    simp only [transferCount, ih]

private theorem scanFrom_boundary (k : ℕ) (offset : ℕ → ℕ) (t : ℕ) :
    scanFrom (2^k-1) offset t = rowMask k offset t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [scanFrom,rowMask,ih]

private theorem walkFrom_boundary {n k} (w : Offsets n k) :
    WalkFrom (2^k-1) (2^k-1) w ↔ ClosedWalk w := by
  simp only [WalkFrom, ClosedWalk, scanFrom_boundary, mayTake, Bool.and_eq_true,
    bne_iff_ne, Bool.not_eq_true', and_assoc]

/-- The explicit row DP evaluates to the number of bounded-displacement derangements. -/
theorem transferCount_eq_derangements (n k : ℕ) :
    transferCount k (2^k-1) n (2^k-1) =
      Nat.card {σ : Equiv.Perm (Fin n) // IsBoundedDerangement k σ} := by
  rw [transferCount_eq_walkFrom_card, ← row_transfer_count_eq_derangement_count]
  exact Nat.card_congr (Equiv.subtypeEquivRight walkFrom_boundary)

end BoundedDisplacement
