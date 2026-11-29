import BoundedDisplacementSeven
import Mathlib.Logic.Function.Iterate

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace Displacement

/-- Join two checked blocks using their common frontier. -/
theorem checkBlock_append {k : Nat} (a b data s t u : Nat)
    (ha : checkBlock k a data s t = true)
    (hb : checkBlock k b (data >>> (64*a)) t u = true) :
    checkBlock k (a+b) data s u = true := by
  induction a generalizing data s with
  | zero =>
    simp only [checkBlock, beq_iff_eq] at ha
    simpa [ha] using hb
  | succ a ih =>
    simp only [checkBlock, Bool.and_eq_true] at ha
    rw [Nat.succ_add,checkBlock,Bool.and_eq_true]
    refine ⟨ha.1, ih (data >>> 64) (advance k s) ha.2 ?_⟩
    simpa only [Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm] using hb

/-- A successful block gives the observed residue after every indicated number of steps. -/
theorem checkBlock_observe {k n data s t : Nat} (h : checkBlock k n data s t = true)
    (i : Nat) (hi : i<n) :
    (((advance k)^[i] s >>> boundaryShift k) &&& (laneBase-1)) =
    ((data >>> (64*i)) &&& (2^64-1)) := by
  induction n generalizing data s i with
  | zero => omega
  | succ n ih =>
    simp only [checkBlock, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have gg := ih h.2 i (by omega)
      rw [Function.iterate_succ_apply]
      simpa only [Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm] using gg

/-- A contiguous sequence of 3,561 observations, stitched from the 24 independently checked blocks. -/
theorem seven_checked_prefix : checkBlock 7 3561 k7terms checkpoint0 checkpoint24 = true := by
  apply checkBlock_append 150 3411 _ _ checkpoint1 _
  · exact block_0
  apply checkBlock_append 150 3261 _ _ checkpoint2 _
  · exact block_1
  apply checkBlock_append 150 3111 _ _ checkpoint3 _
  · exact block_2
  apply checkBlock_append 150 2961 _ _ checkpoint4 _
  · exact block_3
  apply checkBlock_append 150 2811 _ _ checkpoint5 _
  · exact block_4
  apply checkBlock_append 150 2661 _ _ checkpoint6 _
  · exact block_5
  apply checkBlock_append 150 2511 _ _ checkpoint7 _
  · exact block_6
  apply checkBlock_append 150 2361 _ _ checkpoint8 _
  · exact block_7
  apply checkBlock_append 150 2211 _ _ checkpoint9 _
  · exact block_8
  apply checkBlock_append 150 2061 _ _ checkpoint10 _
  · exact block_9
  apply checkBlock_append 150 1911 _ _ checkpoint11 _
  · exact block_10
  apply checkBlock_append 150 1761 _ _ checkpoint12 _
  · exact block_11
  apply checkBlock_append 150 1611 _ _ checkpoint13 _
  · exact block_12
  apply checkBlock_append 150 1461 _ _ checkpoint14 _
  · exact block_13
  apply checkBlock_append 150 1311 _ _ checkpoint15 _
  · exact block_14
  apply checkBlock_append 150 1161 _ _ checkpoint16 _
  · exact block_15
  apply checkBlock_append 150 1011 _ _ checkpoint17 _
  · exact block_16
  apply checkBlock_append 150 861 _ _ checkpoint18 _
  · exact block_17
  apply checkBlock_append 150 711 _ _ checkpoint19 _
  · exact block_18
  apply checkBlock_append 150 561 _ _ checkpoint20 _
  · exact block_19
  apply checkBlock_append 150 411 _ _ checkpoint21 _
  · exact block_20
  apply checkBlock_append 150 261 _ _ checkpoint22 _
  · exact block_21
  apply checkBlock_append 150 111 _ _ checkpoint23 _
  · exact block_22
  exact block_23

/-- Each digit of the numerical certificate is the observation of the exact packed iterate. -/
theorem seven_packed_output (i : Nat) (hi : i < 3561) :
    (((advance 7)^[i] checkpoint0 >>> boundaryShift 7) &&& (laneBase-1)) =
      ((k7terms >>> (64*i)) &&& (2^64-1)) :=
  checkBlock_observe seven_checked_prefix i hi

#print axioms seven_packed_output

end Displacement
