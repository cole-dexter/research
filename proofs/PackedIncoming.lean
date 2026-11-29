import PackedCompaction
import Mathlib.Data.Nat.ModEq

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace Displacement

theorem lane24_div_mod (v m : ℕ) : lane24 v m = (v / (2^24)^m) % (2^24) := by
  rw [lane24,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]

/-- Under the no-carry condition, packed addition is ordinary lane-wise addition. -/
theorem lane24_add (u v : ℕ) (h : ∀ m, lane24 u m + lane24 v m < 2^24) (m : ℕ) :
    lane24 (u+v) m = lane24 u m + lane24 v m := by
  simp only [lane24_div_mod] at h ⊢
  have quot (i : ℕ) : (u+v)/(2^24)^i = u/(2^24)^i + v/(2^24)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,ih]
      exact Nat.add_div_eq_of_add_mod_lt (h i)
  rw [quot,Nat.add_mod,Nat.mod_eq_of_lt (h m)]

theorem lane24_shift (u d m : ℕ) :
    lane24 (u <<< (24*d)) m = if d≤m then lane24 u (m-d) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro h
  rw [lane24_testBit]
  by_cases dm : d≤m
  · rw [if_pos dm,lane24_testBit,Nat.testBit_shiftLeft]
    have h1 : 24*m+h ≥ 24*d := by omega
    have h2 : 24*m+h-24*d = 24*(m-d)+h := by omega
    rw [decide_eq_true h1,Bool.true_and,h2]
  · rw [if_neg dm,Nat.zero_testBit]
    by_cases hh : h<24
    · have h1 : ¬24*m+h ≥ 24*d := by omega
      rw [if_pos hh,Nat.testBit_shiftLeft,decide_eq_false h1,Bool.false_and]
    · rw [if_neg hh]

theorem lane24_alt_mask (u i m : ℕ) (hi : i<14) :
    lane24 (u &&& alternatingMask 14 (2^i)) m =
      if m < 16384 ∧ m%(2*2^i)<2^i then lane24 u m else 0 := by
  apply Nat.eq_of_testBit_eq
  intro h
  rw [lane24_testBit]
  by_cases valid : m<16384 ∧ m%(2*2^i)<2^i
  · rw [if_pos valid,lane24_testBit]
    by_cases hh : h<24
    · rw [if_pos hh,if_pos hh,Nat.testBit_and,mask_lane i m h hi hh,decide_eq_true valid,Bool.and_true]
    · rw [if_neg hh,if_neg hh]
  · rw [if_neg valid,Nat.zero_testBit]
    by_cases hh : h<24
    · rw [if_pos hh,Nat.testBit_and,mask_lane i m h hi hh,decide_eq_false valid,Bool.and_false]
    · rw [if_neg hh]



@[simp] theorem lane24_zero (m : ℕ) : lane24 0 m = 0 := by simp [lane24]

/-- Contribution of the j-th noncentral offset from odd source masks. The low-column
condition is automatic for an odd source. A zero bit in the predecessor is required. -/
def oddLoad (v j m : ℕ) : ℕ :=
  if j+1 = 7 then 0 else
  if 2^j ≤ m then
    if m-2^j < 16384 ∧ (m-2^j)%(2*2^j) < 2^j then
      if m-2^j < 8192 then lane24 v (2*(m-2^j)+1) else 0
    else 0
  else 0

/-- Incoming source sum before reduction. The first term is the forced move
from the even predecessor. -/
def incomingLoad (v m : ℕ) : ℕ → ℕ
  | 0 => if m<8192 then lane24 v (2*m) else 0
  | j+1 => incomingLoad v m j + oddLoad v j m

def packedBefore (v r : ℕ) : ℕ :=
  let odd := compact 14 (v >>> width)
  let even := compact 14 v
  (List.range r).foldl (fun acc j =>
    if j+1 == 7 then acc else
      acc + ((odd &&& alternatingMask 14 (2^j)) <<< (width*2^j))) even

private theorem oddLoad_lt (v j m : ℕ) (valid : ∀ i, lane24 v i < prime) :
    oddLoad v j m < prime := by
  unfold oddLoad
  split_ifs <;> first | exact valid _ | decide

theorem incomingLoad_bound (v m r : ℕ) (valid : ∀ i, lane24 v i < prime) :
    incomingLoad v m r ≤ (r+1)*65520 := by
  induction r with
  | zero =>
    simp only [incomingLoad]
    split_ifs
    · have := valid (2*m); unfold prime at this; omega
    · omega
  | succ j ih =>
    have := oddLoad_lt v j m valid
    unfold prime at this
    simp only [incomingLoad]
    omega

private theorem shifted_lane (v j m : ℕ) (hj : j<14) (nc : j+1≠7) :
    lane24 ((compact 14 (v >>> width) &&& alternatingMask 14 (2^j)) <<< (width*2^j)) m =
      oddLoad v j m := by
  rw [show width*2^j = 24*2^j by rfl,lane24_shift,oddLoad,if_neg nc]
  by_cases x : 2^j≤m
  · rw [if_pos x,if_pos x,lane24_alt_mask _ j _ hj]
    by_cases valid : m-2^j < 16384 ∧ (m-2^j)%(2*2^j)<2^j
    · rw [if_pos valid,if_pos valid,compact_seven_odd_lane]
    · rw [if_neg valid,if_neg valid]
  · rw [if_neg x,if_neg x]

/-- Exact lane semantics of all the incoming additions in the packed transfer. -/
theorem packedBefore_lane (v r : ℕ) (hr : r≤14) (valid : ∀ i, lane24 v i < prime) (m : ℕ) :
    lane24 (packedBefore v r) m = incomingLoad v m r := by
  induction r generalizing m with
  | zero => exact compact_seven_even_lane v m
  | succ j ih =>
    have hj : j<14 := by omega
    have lowerRounds := ih (by omega)
    by_cases nc : j+1=7
    · have same : packedBefore v (j+1) = packedBefore v j := by
        simp only [packedBefore,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,beq_iff_eq,if_pos nc]
      rw [same,incomingLoad,show oddLoad v j m = 0 by simp [oddLoad,nc],Nat.add_zero,lowerRounds]
    · let c := ((compact 14 (v >>> width) &&& alternatingMask 14 (2^j)) <<< (width*2^j))
      have coeff (i : ℕ) : lane24 c i = oddLoad v j i := shifted_lane v j i hj nc
      have step : packedBefore v (j+1) = packedBefore v j + c := by
        simp only [packedBefore,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,beq_iff_eq,if_neg nc,c]
      have safe (i : ℕ) : lane24 (packedBefore v j) i + lane24 c i < 2^24 := by
        rw [lowerRounds i,coeff]
        have A := incomingLoad_bound v i j valid
        have B := oddLoad_lt v j i valid
        unfold prime at B
        omega
      rw [step,lane24_add _ _ safe,lowerRounds,coeff,incomingLoad]

theorem incomingLoad_outside (v m r : ℕ) (hr : r≤14) (hm : 16384≤m) :
    incomingLoad v m r = 0 := by
  induction r with
  | zero => simp [incomingLoad,show ¬m<8192 by omega]
  | succ j ih =>
    have hpow : 2^j≤8192 := calc
      2^j ≤ 2^13 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 8192 := by decide
    rw [incomingLoad,ih (by omega)]
    unfold oddLoad
    split_ifs <;> omega

set_option exponentiation.threshold 450000 in
theorem packedBefore_width (v : ℕ) (valid : ∀ i, lane24 v i < prime) :
    packedBefore v 14 < 2^(24*16384) := by
  have high (j : ℕ) (hj : 24*16384 ≤ j) :
      (packedBefore v 14).testBit j = false := by
    let m := j/24
    let h := j%24
    have hh : h<24 := Nat.mod_lt _ (by decide)
    have hm : 16384≤m := by dsimp [m]; omega
    have e : 24*m+h=j := by dsimp [m,h]; omega
    have z := packedBefore_lane v 14 (by decide) valid m
    rw [incomingLoad_outside _ _ _ (by decide) hm] at z
    have hb := congrArg (fun a : ℕ => a.testBit h) z
    simp only [lane24_testBit,if_pos hh,e,Nat.zero_testBit] at hb
    exact hb
  have le : packedBefore v 14 ≤ 2^(24*16384)-1 := by
    apply Nat.le_of_testBit
    intro j hj
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    by_contra! h
    rw [high _ h] at hj
    contradiction
  have pos : 0 < (2:ℕ)^(24*16384) := Nat.pow_pos (by decide)
  omega

end Displacement
