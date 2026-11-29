import BoundedDisplacementInjective
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.

namespace Displacement
open BoundedDisplacement
/-- Setting an unused bit is addition by its place value. -/
private theorem clear_add (x j : ℕ) (h : x.testBit j = false) : x ||| 2^j = x+2^j := by
  induction j generalizing x with
  | zero =>
    simp only [Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one,decide_eq_false_iff_not] at h
    have hd : (x ||| 1)/2 = x / 2 := by simp [Nat.or_div_two]
    have hm : (x ||| 1)%2=1 := (Nat.or_mod_two_eq_one).mpr (Or.inr rfl)
    simp only [pow_zero]
    omega
  | succ j ih =>
    have ih' := ih (x/2) (by rwa [Nat.testBit_div_two])
    rw [pow_succ]
    have hd : (x ||| 2^j*2)/2 = x/2+2^j := by simpa [Nat.or_div_two] using ih'
    have hm : (x ||| 2^j*2) % 2 = 1 ↔ x%2=1 := by simp [Nat.or_mod_two_eq_one]
    omega


/-- Recover the only candidate predecessor at width seven, for a fixed target
and a fixed offset letter. `none` denotes an empty incoming fiber. -/
def predMask (m : Mask 7) (a : Letter 7) : Option (Mask 7) :=
  match a.val with
  | 0 => if h : m.val<8192 then some ⟨2*m.val,by change 2*m.val<16384; omega⟩ else none
  | j+1 =>
    if j+1=7 then none else if 2^j≤m.val then
      if m.val-2^j<16384 ∧ (m.val-2^j)%(2*2^j)<2^j then
        if h : m.val-2^j<8192 then
          some ⟨2*(m.val-2^j)+1,by change 2*(m.val-2^j)+1<16384; omega⟩
        else none
      else none
    else none


/-- Express a legal bit-mask step using only integer arithmetic. -/
private theorem arEdge (m s : Mask 7) (a : Letter 7) :
    (mayTake 7 s.val a = true ∧ stepMask s a = m) ↔
      a.val ≠ 7 ∧ s.val/2^a.val%2=0 ∧ (s.val%2=1 ∨ a.val=0) ∧
        (s.val+2^a.val)/2=m.val := by
  have cl : s.val.testBit a.val=false ↔ s.val/2^a.val%2=0 := by
    simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not]
    omega
  have lo : (s.val ||| 2^a.val).testBit 0 = true ↔ s.val%2=1 ∨ a.val=0 := by
    rw [Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_eq_decide_div_mod_eq]
    simp
  simp only [mayTake,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',cl,lo]
  constructor
  · rintro ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩
    have hh := congrArg Fin.val hd
    change (s.val ||| 2^a.val) >>> 1 = m.val at hh
    rw [clear_add _ _ (cl.mpr hb),Nat.shiftRight_eq_div_pow] at hh
    exact ⟨ha,hb,hc,hh⟩
  · rintro ⟨ha,hb,hc,hd⟩
    refine ⟨⟨⟨ha,hb⟩,hc⟩,Fin.ext ?_⟩
    change (s.val ||| 2^a.val) >>> 1 = m.val
    rw [clear_add _ _ (cl.mpr hb),Nat.shiftRight_eq_div_pow]
    exact hd

set_option maxHeartbeats 5000000 in
/-- Invert a labeled edge by checking its fifteen possible offsets symbolically. -/
theorem predMask_eq_some_iff (m s : Mask 7) (a : Letter 7) :
    predMask m a = some s ↔ mayTake 7 s.val a = true ∧ stepMask s a = m := by
  rw [arEdge]
  have hm : m.val<16384 := m.isLt
  have hs : s.val<16384 := s.isLt
  fin_cases a <;>
    norm_num [predMask,Fin.ext_iff] <;>
    try omega
  all_goals simp

end Displacement
