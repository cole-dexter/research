import BoundedDisplacementCheckpoints
import PackedIncoming
import BoundedDisplacementOrder
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace Displacement
open BoundedDisplacement
abbrev SevenField := ZMod 65521
theorem modulus_prime : Nat.Prime 65521 := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm htop hd
  have hb : Nat.sqrt 65521 = 255 := by decide +kernel
  rw [hb] at htop
  have hy := List.all_eq_true.mp prime_trial_divisions.2 (m-2) (List.mem_range.mpr (by omega))
  have hne : prime % (m-2+2) ≠ 0 := by simpa using hy
  rw [show m-2+2=m by omega] at hne
  exact hne (Nat.mod_eq_zero_of_dvd hd)
local instance : Fact (Nat.Prime 65521) := ⟨modulus_prime⟩

/-- Pair a packed forward distribution with a function of the destination mask. -/
noncomputable def maskPairing (v : Nat) (f : Mask 7 → SevenField) : SevenField :=
  ∑ m, (lane24 v m.val : SevenField) * f m

private theorem lane_one (j : Nat) : lane24 1 j = if j=0 then 1 else 0 := by
  cases j with
  | zero => decide
  | succ j =>
    rw [lane24_div_mod, if_neg (by omega)]
    have h : 1 < (2^24 : Nat)^(j+1) := Nat.one_lt_pow (by omega) (by decide)
    rw [Nat.div_eq_of_lt h, Nat.zero_mod]

theorem checkpoint0_lane (m : Nat) : lane24 checkpoint0 m = if m=127 then 1 else 0 := by
  change lane24 (1 <<< (24*127)) m = _
  rw [lane24_shift]
  by_cases h : 127 ≤ m
  · rw [if_pos h,lane_one]
    simp only [show (m-127=0) ↔ m=127 by omega]
  · rw [if_neg h,if_neg (by omega)]

private theorem seed_pairing (f : Mask 7 → SevenField) : maskPairing checkpoint0 f = f (boundaryMask 7) := by
  classical
  have aux (s : Mask 7) : s.val=127 ↔ s=boundaryMask 7 := by
    change s.val = (boundaryMask 7).val ↔ _
    exact Fin.val_inj
  simp [maskPairing,checkpoint0_lane,aux,ite_mul]

private theorem pairing_boundary (v : Nat) :
    maskPairing v (fun t => if t.val = 2^7-1 then 1 else 0) =
      (lane24 v 127 : SevenField) := by
  classical
  have aux (s : Mask 7) : s.val=2^7-1 ↔ s=boundaryMask 7 := by
    change s.val = (boundaryMask 7).val ↔ _
    exact Fin.val_inj
  simp only [maskPairing,aux,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl

/-- Adjointness at one step identifies all 3,561 checked residues with true permutation counts. -/
theorem seven_outputs_of_adjoint
    (hcanon : ∀ v, (∀ m, lane24 v m < prime) → ∀ m, lane24 (advance 7 v) m < prime)
    (hadj : ∀ v, (∀ m, lane24 v m < prime) → ∀ f,
      maskPairing (advance 7 v) f = maskPairing v (rowOperator 7 f))
    (i : Nat) (hi : i<3561) :
    (((k7terms >>> (64*i)) &&& (2^64-1) : Nat) : SevenField) =
      (derangementCount 7 i : SevenField) := by
  let v (j : Nat) := (advance 7)^[j] checkpoint0
  have init (m : Nat) : lane24 checkpoint0 m < prime := by
    rw [checkpoint0_lane]; split <;> decide
  have good (j m : Nat) : lane24 (v j) m < prime := by
    induction j generalizing m with
    | zero => exact init m
    | succ j ih =>
      change lane24 ((advance 7)^[j+1] checkpoint0) m < prime
      rw [Function.iterate_succ_apply']
      exact hcanon (v j) ih m
  have move (j : Nat) (f : Mask 7 → SevenField) :
      maskPairing (v j) f = ((rowOperator 7)^[j] f) (boundaryMask 7) := by
    induction j generalizing f with
    | zero => exact seed_pairing f
    | succ j ih =>
      change maskPairing ((advance 7)^[j+1] checkpoint0) f = _
      rw [Function.iterate_succ_apply',hadj _ (good j),ih,Function.iterate_succ_apply]
  let seed : Mask 7 → SevenField := fun t => if t.val = 2^7-1 then 1 else 0
  have eq := move i seed
  change maskPairing (v i) (fun t => if t.val = 2^7-1 then 1 else 0) = _ at eq
  rw [pairing_boundary] at eq
  dsimp only [seed] at eq
  rw [iterate_rowOperator_count (K:=SevenField) 7 (2^7-1) i (boundaryMask 7)] at eq
  change _ = (transferCount 7 (2^7-1) i (2^7-1) : SevenField) at eq
  rw [transferCount_eq_derangements] at eq
  rw [← seven_packed_output i hi]
  exact eq

#print axioms seven_outputs_of_adjoint
end Displacement
