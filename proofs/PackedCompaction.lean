import BoundedDisplacementSeven
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace Displacement

/-- n copies of a low block of w ones followed by w zeros. -/
def striped (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^(2*w)*striped w n + (2^w-1)

private theorem striped_size (w n : ℕ) :
    (2^w+1)*striped w n + 1 = 2^(2*w*n) := by
  induction n with
  | zero => simp [striped]
  | succ n ih =>
    rw [Nat.mul_succ,pow_add,← ih,striped, two_mul w, pow_add]
    have p : 0 < (2:ℕ)^w := by positivity
    generalize (2:ℕ)^w=b at p ⊢
    cases b with
    | zero => omega
    | succ b => simp only [Nat.succ_sub_one]; ring

private theorem striped_bit (w n j : ℕ) (hw : 0<w) :
    (striped w n).testBit j = decide (j < 2*w*n ∧ j % (2*w) < w) := by
  induction n generalizing j with
  | zero => simp [striped]
  | succ n ih =>
    have hs : 2^w-1 < 2^(2*w) := by
      have ht : (2:ℕ)^w ≤ 2^(2*w) := Nat.pow_le_pow_right (by decide) (by omega)
      have hp : 0 < (2:ℕ)^w := by positivity
      omega
    rw [striped,Nat.testBit_two_pow_mul_add _ hs]
    by_cases low : j<2*w
    · rw [if_pos low,Nat.testBit_two_pow_sub_one,Nat.mod_eq_of_lt low,Nat.mul_succ]
      simp [show j < 2*w*n+2*w by omega]
    · rw [if_neg low,ih,Nat.mul_succ]
      have hmod : (j-2*w) % (2*w) = j % (2*w) := by
        have he : j = j-2*w+2*w := by omega
        conv_rhs => rw [he,Nat.add_mod_right]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,decide_eq_true_eq]
      omega

set_option exponentiation.threshold 450000 in
private theorem alternatingMask_striped (i : ℕ) (hi : i < 14) :
    alternatingMask 14 (2^i) = striped (24*2^i) (2^(13-i)) := by
  have s := striped_size (24*2^i) (2^(13-i))
  have ne : 2*(24*2^i)*2^(13-i) = 24*2^14 := by
    interval_cases i <;> decide
  rw [ne] at s
  have pos : 0 < (2:ℕ)^(24*2^i)+1 := Nat.succ_pos _
  have he : 2^(24*2^14)-1 = ((2:ℕ)^(24*2^i)+1)*striped (24*2^i) (2^(13-i)) := by omega
  simp only [alternatingMask,width,Nat.one_shiftLeft]
  rw [he,Nat.mul_div_cancel_left _ pos]

theorem alternatingMask_bit (i j : ℕ) (hi : i < 14) :
    (alternatingMask 14 (2^i)).testBit j =
      decide (j < 24*2^14 ∧ j % (48*2^i) < 24*2^i) := by
  rw [alternatingMask_striped i hi,striped_bit]
  · have he : 2*(24*2^i)*2^(13-i) = 24*2^14 := by interval_cases i <;> decide
    rw [he]
    congr 4; ring
  · positivity



theorem mask_lane (i m h : ℕ) (hi : i<14) (hh : h<24) :
    (alternatingMask 14 (2^i)).testBit (24*m+h) =
      decide (m<16384 ∧ m%(2*2^i) < 2^i) := by
  rw [alternatingMask_bit i _ hi]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  interval_cases i <;> norm_num <;> omega

/-- The first r rounds of the exact parity compactor used by the width-seven checker. -/
def compactRounds (r v : ℕ) : ℕ :=
  (List.range r).foldl (fun x i =>
    (x ||| (x >>> (width*2^i))) &&& alternatingMask 14 (2^(i+1)))
    (v &&& alternatingMask 14 1)

private theorem compaction_routing (i m : ℕ) (hi : i < 13)
    (good : m<16384 ∧ m%(2*2^(i+1)) < 2^(i+1)) :
    ((m<16384 ∧ m%(2*2^i) < 2^i) ∧
      ¬(m+2^i<16384 ∧ (m+2^i)%(2*2^i) < 2^i) ∧
      m+m%(2^i) = m+m%(2^(i+1))) ∨
    (¬(m<16384 ∧ m%(2*2^i) < 2^i) ∧
      (m+2^i<16384 ∧ (m+2^i)%(2*2^i) < 2^i) ∧
      m+2^i+(m+2^i)%(2^i) = m+m%(2^(i+1))) := by
  interval_cases i <;> norm_num at * <;> omega



private theorem compactRounds_bit (v r : ℕ) (hr : r<14) (m h : ℕ) (hh : h<24) :
    (compactRounds r v).testBit (24*m+h) =
      if m<16384 ∧ m%(2*2^r)<2^r then v.testBit (24*(m + m%(2^r))+h) else false := by
  induction r generalizing m with
  | zero =>
    simp only [compactRounds,List.range_zero,List.foldl_nil,Nat.testBit_and]
    rw [show (1:ℕ)=2^0 by decide, mask_lane 0 m h (by decide) hh]
    rw [show m%2^0 = 0 by omega, Nat.add_zero]
    by_cases valid : m<16384 ∧ m%(2*2^0)<2^0
    · simp only [if_pos valid,decide_eq_true valid,Bool.and_true]
    · simp only [if_neg valid,decide_eq_false valid,Bool.and_false]
  | succ r ih =>
    have hr' : r<14 := by omega
    have step : compactRounds (r+1) v =
        (compactRounds r v ||| (compactRounds r v >>> (width*2^r))) &&&
        alternatingMask 14 (2^(r+1)) := by
      simp [compactRounds,List.range_succ]
    rw [step,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,mask_lane (r+1) m h hr hh]
    rw [show width*2^r+(24*m+h)=24*(m+2^r)+h by unfold width; ring]
    rw [ih hr' m,ih hr' (m+2^r)]
    by_cases good : m<16384 ∧ m%(2*2^(r+1)) < 2^(r+1)
    · rcases compaction_routing r m (by omega) good with ⟨a,b,e⟩ | ⟨a,b,e⟩
      · simp only [if_pos a,if_neg b,if_pos good,decide_eq_true good,Bool.or_false,Bool.and_true,e]
      · simp only [if_neg a,if_pos b,if_pos good,decide_eq_true good,Bool.false_or,Bool.and_true,e]
    · simp only [if_neg good,decide_eq_false good,Bool.and_false]

/-- Every bit of the width-seven shuffle is an exact gather from the even
lanes. All destinations at and above lane 8192 are zero. -/
theorem compact_seven_bit (v m h : ℕ) (hh : h<24) :
    (compact 14 v).testBit (24*m+h) =
      if m<8192 then v.testBit (24*(2*m)+h) else false := by
  change (compactRounds 13 v).testBit (24*m+h) = _
  rw [compactRounds_bit v 13 (by decide) m h hh]
  norm_num
  by_cases hm : m<8192
  · have hm' : m<16384 := by omega
    simp [hm,hm',Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hm',two_mul]
  · have hn : ¬(m<16384 ∧ m%16384<8192) := by omega
    simp [hm,hn]



/-- The integer in a single 24-bit packed lane. -/
def lane24 (v m : ℕ) : ℕ := (v >>> (24*m)) &&& (2^24-1)

theorem lane24_testBit (v m h : ℕ) :
    (lane24 v m).testBit h = if h<24 then v.testBit (24*m+h) else false := by
  unfold lane24
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  by_cases condition : h<24 <;> simp only [condition,decide_true,decide_false,
    Bool.and_false,Bool.and_true,if_true,if_false]

/-- The even branch of the width-seven transfer gathers adjacent even-indexed lanes. -/
theorem compact_seven_even_lane (v m : ℕ) :
    lane24 (compact 14 v) m = if m<8192 then lane24 v (2*m) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro h
  by_cases hm : m<8192
  · rw [if_pos hm,lane24_testBit,lane24_testBit]
    by_cases hh : h<24
    · rw [if_pos hh,if_pos hh,compact_seven_bit _ _ _ hh,if_pos hm]
    · rw [if_neg hh,if_neg hh]
  · rw [if_neg hm,lane24_testBit]
    by_cases hh : h<24
    · rw [if_pos hh,compact_seven_bit _ _ _ hh,if_neg hm,Nat.zero_testBit]
    · rw [if_neg hh,Nat.zero_testBit]

/-- The odd branch of the width-seven transfer gathers the interleaved odd lanes. -/
theorem compact_seven_odd_lane (v m : ℕ) :
    lane24 (compact 14 (v >>> width)) m = if m<8192 then lane24 v (2*m+1) else 0 := by
  rw [compact_seven_even_lane]
  by_cases hm : m<8192
  · rw [if_pos hm,if_pos hm]
    apply Nat.eq_of_testBit_eq
    intro h
    rw [lane24_testBit,lane24_testBit,Nat.testBit_shiftRight]
    rw [show width+(24*(2*m)+h) = 24*(2*m+1)+h by unfold width; ring]
  · rw [if_neg hm,if_neg hm]

end Displacement
