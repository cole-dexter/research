import PackedSimulation
import Mathlib.Data.ZMod.Basic
import PackedEdges
import Mathlib.Algebra.BigOperators.Fin

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.

namespace Displacement
open BoundedDisplacement

private def letterLoad (v m : ℕ) : ℕ → ℕ
  | 0 => if m<8192 then lane24 v (2*m) else 0
  | j+1 => oddLoad v j m

private theorem load_as_range (v m r : ℕ) :
    incomingLoad v m r = ∑ j ∈ Finset.range (r+1), letterLoad v m j := by
  induction r with
  | zero => simp [incomingLoad,letterLoad]
  | succ r ih => rw [incomingLoad,ih,Finset.sum_range_succ _ (r+1)]; rfl

private theorem letterLoad_pred (v : ℕ) (m : Mask 7) (a : Letter 7) :
    letterLoad v m.val a.val = (predMask m a).elim 0 (fun s => lane24 v s.val) := by
  cases h : a.val with
  | zero =>
    simp only [letterLoad,predMask,h]
    split_ifs <;> rfl
  | succ j =>
    simp only [letterLoad,predMask,h,oddLoad]
    split_ifs <;> rfl

private theorem pred_fiber_sum
    (correct : ∀ (m s : Mask 7) (a : Letter 7),
      predMask m a = some s ↔ mayTake 7 s.val a = true ∧ stepMask s a = m)
    (v : ℕ) (m : Mask 7) (a : Letter 7) :
    (predMask m a).elim 0 (fun s => lane24 v s.val) =
      ∑ s : Mask 7, if mayTake 7 s.val a = true ∧ stepMask s a=m then lane24 v s.val else 0 := by
  cases h : predMask m a with
  | none =>
    symm
    apply Finset.sum_eq_zero
    intro s _
    apply if_neg
    intro good
    have := (correct m s a).mpr good
    simp [h] at this
  | some t =>
    rw [Finset.sum_eq_single t]
    · simp only [Option.elim_some, if_pos ((correct m t a).mp h)]
    · intro s _ ne
      apply if_neg
      intro good
      have eq := (correct m s a).mpr good
      rw [h] at eq
      exact ne (Option.some.inj eq).symm
    · simp

private theorem load_matrix
    (correct : ∀ (m s : Mask 7) (a : Letter 7),
      predMask m a = some s ↔ mayTake 7 s.val a = true ∧ stepMask s a = m)
    (v : ℕ) (m : Mask 7) :
    incomingLoad v m.val 14 = ∑ s : Mask 7, ∑ a : LegalLetters 7 s.val,
      if stepMask s a.val=m then lane24 v s.val else 0 := by
  classical
  calc
    incomingLoad v m.val 14 = ∑ a : Letter 7, letterLoad v m.val a.val := by
      rw [load_as_range,Fin.sum_univ_eq_sum_range]
    _ = ∑ a : Letter 7, ∑ s : Mask 7,
        if mayTake 7 s.val a = true ∧ stepMask s a=m then lane24 v s.val else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [letterLoad_pred,pred_fiber_sum correct]
    _ = ∑ s : Mask 7, ∑ a : Letter 7,
        if mayTake 7 s.val a = true ∧ stepMask s a=m then lane24 v s.val else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      let f (a : Letter 7) := if stepMask s a=m then lane24 v s.val else 0
      have h := Finset.sum_subtype (F := inferInstanceAs (Fintype (LegalLetters 7 s.val))) (p := fun a : Letter 7 => mayTake 7 s.val a = true) (Finset.univ.filter (fun a : Letter 7 => mayTake 7 s.val a = true))
        (fun a => by simp) f
      change _ = ∑ a : LegalLetters 7 s.val, f a.val
      rw [← h, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases good : mayTake 7 s.val a = true <;> simp [good,f]

theorem incoming_adjoint_of_inverse {R : Type*} [Semiring R]
    (correct : ∀ (m s : Mask 7) (a : Letter 7),
      predMask m a = some s ↔ mayTake 7 s.val a = true ∧ stepMask s a = m)
    (v : ℕ) (f : Mask 7 → R) :
    ∑ m : Mask 7, (incomingLoad v m.val 14 : R) * f m =
      ∑ s : Mask 7, (lane24 v s.val : R) * rowOperator 7 f s := by
  classical
  let term (s : Mask 7) (a : LegalLetters 7 s.val) (m : Mask 7) : R :=
    if stepMask s a.val=m then (lane24 v s.val : R)*f m else 0
  calc
    ∑ m : Mask 7, (incomingLoad v m.val 14 : R)*f m =
        ∑ m : Mask 7, ∑ s : Mask 7, ∑ a : LegalLetters 7 s.val, term s a m := by
      apply Finset.sum_congr rfl
      intro m _
      rw [load_matrix correct,Nat.cast_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [Nat.cast_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : stepMask s a.val=m <;> simp [term,h]
    _ = ∑ s : Mask 7, ∑ m : Mask 7, ∑ a : LegalLetters 7 s.val, term s a m := Finset.sum_comm
    _ = ∑ s : Mask 7, ∑ a : LegalLetters 7 s.val, ∑ m : Mask 7, term s a m := by
      apply Finset.sum_congr rfl
      intro s _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [rowOperator,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp [term]


theorem advance_adjoint_of_inverse
    (correct : ∀ (m s : Mask 7) (a : Letter 7),
      predMask m a = some s ↔ mayTake 7 s.val a = true ∧ stepMask s a = m)
    (v : ℕ) (valid : ∀ i, lane24 v i < prime) (f : Mask 7 → ZMod 65521) :
    ∑ m : Mask 7, (lane24 (advance 7 v) m.val : ZMod 65521)*f m =
      ∑ s : Mask 7, (lane24 v s.val : ZMod 65521)*rowOperator 7 f s := by
  rw [← incoming_adjoint_of_inverse correct]
  apply Finset.sum_congr rfl
  intro m _
  rw [advance_seven_lane v m.val valid m.isLt]
  congr 1
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _)


/-- Adjointness of the exact width-seven packed step and the legal mask transfer. -/
theorem advance_seven_adjoint
    (v : ℕ) (valid : ∀ i, lane24 v i < prime) (f : Mask 7 → ZMod 65521) :
    ∑ m : Mask 7, (lane24 (advance 7 v) m.val : ZMod 65521)*f m =
      ∑ s : Mask 7, (lane24 v s.val : ZMod 65521)*rowOperator 7 f s :=
  advance_adjoint_of_inverse predMask_eq_some_iff v valid f

end Displacement
