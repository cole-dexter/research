import BoundedDisplacementDP
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace BoundedDisplacement

/-- A finite state space for row transfer, containing all occupation counts. -/
abbrev Mask (k : ℕ) := Fin (2^(2*k))

private theorem step_bound {k s : ℕ} (hs : s < 2^(2*k)) (a : Letter k) :
    nextRowState s a < 2^(2*k) := by
  have ht : 2^(2*k) < 2^(2*k+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have ho := Nat.or_lt_two_pow (hs.trans ht)
    (Nat.pow_lt_pow_right (by decide : 1<2) a.isLt)
  rw [Nat.pow_succ] at ho
  dsimp [nextRowState]
  rw [Nat.shiftRight_eq_div_pow]
  omega

def stepMask {k : ℕ} (s : Mask k) (a : Letter k) : Mask k :=
  ⟨nextRowState s a,step_bound s.isLt a⟩

/-- Evaluate one row of the ordinary labeled transfer on a state function. -/
def rowOperator {A : Type*} [AddCommMonoid A] (k : ℕ) (f : Mask k → A) (s : Mask k) : A :=
  ∑ a : LegalLetters k s, f (stepMask s a.val)

private theorem agrees_at {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCancelCommMonoid A]
    (p : ι) (f g : ι → A) (total : ∑ i, f i = ∑ i, g i) (others : ∀ i, i ≠ p → f i = g i) :
    f p = g p := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ p),
      ← Finset.add_sum_erase _ g (Finset.mem_univ p)] at total
  have eq : ∑ i ∈ Finset.univ.erase p, f i = ∑ i ∈ Finset.univ.erase p, g i :=
    Finset.sum_congr rfl (fun i hi => others i (Finset.mem_erase.mp hi).1)
  rw [eq] at total
  exact add_right_cancel total

private theorem bit_even (t : ℕ) : (2*t).testBit 0 = false := by
  simp [Nat.testBit_eq_decide_div_mod_eq]

private def forced {k t : ℕ} (hk : 0<k) : LegalLetters k (2*t) :=
  ⟨⟨0,by omega⟩,by simp [mayTake, hk.ne]⟩

private theorem forced_only {k t : ℕ} (hk : 0<k) (a : LegalLetters k (2*t)) :
    a = forced hk := by
  have h := a.property
  simp only [mayTake,Bool.and_eq_true,Nat.testBit_or,Nat.testBit_two_pow,
    bit_even,Bool.false_or,decide_eq_true_eq] at h
  exact Subtype.ext (Fin.ext h.2)

private theorem forced_step {k t : ℕ} (hk : 0<k) :
    nextRowState (2*t) (forced (t:=t) hk).val = t := by
  simp [nextRowState,forced,Nat.shiftRight_eq_div_pow,Nat.or_div_two]

private def appended {k t : ℕ} (hk : 0<k) (hs : 2*t+1 < 2^(2*k)) : LegalLetters k (2*t+1) :=
  ⟨⟨2*k,by omega⟩,by
    have hn : 2*k ≠ k := by omega
    simp [mayTake,hn, Nat.testBit_lt_two_pow hs]⟩

private theorem appended_step {k t : ℕ} (hk : 0<k) (hs : 2*t+1<2^(2*k)) :
    nextRowState (2*t+1) (appended hk hs).val = t + 2^(2*k-1) := by
  dsimp [nextRowState,appended]
  rw [Nat.or_two_pow_eq_add_of_lt hs,Nat.shiftRight_eq_div_pow]
  have he : 2^(2*k) = 2^(2*k-1)*2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  omega

private theorem other_step {k t : ℕ} (hk : 0<k) (hs : 2*t+1<2^(2*k))
    (a : LegalLetters k (2*t+1)) (ha : a ≠ appended hk hs) :
    nextRowState (2*t+1) a.val < 2^(2*k-1) := by
  have he : 2^(2*k) = 2^(2*k-1)*2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  have ha' : a.val.val ≠ 2*k := fun ea => ha (Subtype.ext (Fin.ext ea))
  have ha'' : a.val.val < 2*k := by have := a.val.isLt; omega
  have ho := Nat.or_lt_two_pow hs (Nat.pow_lt_pow_right (by decide : 1<2) ha'')
  dsimp [nextRowState]
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-- The exact labeled one-row transfer is injective at every positive width.
The coefficient group can in particular be the integers or any field. -/
theorem rowOperator_injective {A : Type*} [AddCancelCommMonoid A] {k : ℕ} (hk : 0<k) :
    Function.Injective (rowOperator (A:=A) k) := by
  intro f g h
  have he : 2^(2*k) = 2^(2*k-1)*2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  have low (t : Mask k) (ht : t.val < 2^(2*k-1)) : f t = g t := by
    let s : Mask k := ⟨2*t.val,by omega⟩
    let z : LegalLetters k s := forced hk
    have hs : stepMask s z.val = t := Fin.ext (forced_step hk)
    have total := congrFun h s
    have hv := agrees_at z (fun a => f (stepMask s a.val)) (fun a => g (stepMask s a.val))
      total (fun a ha => (ha (forced_only hk a)).elim)
    simpa only [hs] using hv
  funext y
  by_cases hy : y.val < 2^(2*k-1)
  · exact low y hy
  · let t := y.val - 2^(2*k-1)
    have hylt := y.isLt
    have hys : t + 2^(2*k-1) = y.val := by dsimp [t]; omega
    have hb : 2*t+1 < 2^(2*k) := by omega
    let s : Mask k := ⟨2*t+1,hb⟩
    let z : LegalLetters k s := appended hk hb
    have hs : stepMask s z.val = y := Fin.ext ((appended_step hk hb).trans hys)
    have total := congrFun h s
    have hv := agrees_at z (fun a => f (stepMask s a.val)) (fun a => g (stepMask s a.val))
      total (fun a ha => low _ (other_step hk hb a ha))
    simpa only [hs] using hv

/-- The operator gives exactly the finite dynamic-programming row over natural coefficients. -/
theorem rowOperator_transferCount (k target n : ℕ) (s : Mask k) :
    rowOperator k (fun t => transferCount k target n t) s =
      transferCount k target (n+1) s := rfl

end BoundedDisplacement
