import PackedIncoming
import PackedReduction

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace Displacement

set_option maxRecDepth 65536
set_option exponentiation.threshold 450000

/-- Each lane of the checked bit-parallel step is its ordinary incoming load,
reduced in the prime field used by the certificate. -/
theorem advance_seven_lane (v m : ℕ) (valid : ∀ i, lane24 v i < prime) (hm : m<16384) :
    lane24 (advance 7 v) m = incomingLoad v m 14 % prime := by
  have hx := packedBefore_width v valid
  have hd (i : ℕ) (_ : i<16384) : lane24 (packedBefore v 14) i < 16*prime := by
    rw [packedBefore_lane _ _ (by decide) valid]
    have h := incomingLoad_bound v i 14 valid
    unfold prime
    omega
  change lane24 ([8,4,2,1].foldl (fun z b => subtractIf (ones 14) (b*prime) z) (packedBefore v 14)) m = _
  rw [reduce_lanes_k7 _ hx hd m hm,packedBefore_lane _ _ (by decide) valid]

theorem advance_seven_width (v : ℕ) (valid : ∀ i, lane24 v i < prime) :
    advance 7 v < 2^(24*16384) :=
  by
    change [8,4,2,1].foldl (fun z b => subtractIf (ones 14) (b*prime) z) (packedBefore v 14) < _
    exact reduce_lanes_k7_size (packedBefore v 14) (packedBefore_width v valid)

theorem advance_seven_canonical (v : ℕ) (valid : ∀ i, lane24 v i < prime) (m : ℕ) :
    lane24 (advance 7 v) m < prime := by
  by_cases hm : m<16384
  · rw [advance_seven_lane _ _ valid hm]
    exact Nat.mod_lt _ (by decide)
  · have bound := advance_seven_width v valid
    have hi : advance 7 v < 2^(24*m) :=
      bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [lane24,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt hi]
    decide

end Displacement
