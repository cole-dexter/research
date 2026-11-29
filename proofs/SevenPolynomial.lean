import PackedPolynomial
import ConvolutionBound
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Coprime.Basic

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace DisplacementPolynomial
open Polynomial
open Displacement (k7terms p7 q7 u7 v7)

set_option maxRecDepth 1200
set_option maxHeartbeats 200000

noncomputable abbrev pN := unpack 1780 p7
noncomputable abbrev qN := unpack 1781 q7
noncomputable abbrev sN := unpack 3560 (k7terms >>> 64)
noncomputable abbrev uN := unpack 1780 u7
noncomputable abbrev vN := unpack 1780 v7
noncomputable abbrev red (f : ℕ[X]) : K[X] := f.map (Nat.castRingHom K)

/- The standalone certificate imports Std and uses its natural-power instance. -/
private abbrev certPow (a b : ℕ) : ℕ :=
  @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) a b

private def pad : ℕ := Displacement.prime * ((certPow 2 (64*3560)-1)/(certPow 2 64-1))
private def remnant := q7*(k7terms >>> 64)+pad-p7

/- Auxiliary magnitude checks for the packed subtraction and the all-prime padding. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem auxiliary_bounds :
    boundedDigits (2^63) 5400 remnant = true ∧
    boundedDigits (prime+1) 3560 pad = true ∧ Displacement.vanishes 3560 pad = true ∧
    p7 ≤ q7*(k7terms >>> 64)+pad := by decide +kernel

attribute [local irreducible] q7 p7 k7terms Displacement.vanishes

private theorem original_pade : Displacement.vanishes 3560 remnant = true := by
  simpa only [remnant,pad,certPow] using Displacement.pade_congruence

private theorem spec {b n a : ℕ} (h : boundedDigits b n a = true) :
    (unpack n a).eval radix = a ∧ ∀ i, (unpack n a).coeff i ≤ b := by
  have ⟨ha,hb⟩ := bounded_unpack h
  refine ⟨eval_unpack n a ha,?_⟩
  intro i
  rw [coeff_unpack]
  split
  · exact Nat.le_of_lt (hb _ (by assumption))
  · exact Nat.zero_le _

private theorem Pspec : pN.eval radix = p7 ∧ ∀ i, pN.coeff i ≤ prime :=
  spec (from_reduced Displacement.canonical_inputs.2.1)
private theorem Qspec : qN.eval radix = q7 ∧ ∀ i, qN.coeff i ≤ prime :=
  spec (from_reduced Displacement.canonical_inputs.2.2.1)
private theorem Uspec : uN.eval radix = u7 ∧ ∀ i, uN.coeff i ≤ prime :=
  spec (from_reduced Displacement.canonical_inputs.2.2.2.1)
private theorem Vspec : vN.eval radix = v7 ∧ ∀ i, vN.coeff i ≤ prime :=
  spec (from_reduced Displacement.canonical_inputs.2.2.2.2)

private theorem Sspec : sN.eval radix = k7terms >>> 64 ∧ ∀ i, sN.coeff i ≤ prime := by
  apply spec
  apply from_reduced
  have ht := Displacement.canonical_inputs.1
  exact (Bool.and_eq_true_iff.mp ht).2

private theorem degP : pN.natDegree ≤ 1779 := degree_unpack _ (by decide : 0<1780)
private theorem degQ : qN.natDegree ≤ 1780 := degree_unpack _ (by decide : 0<1781)
private theorem degU : uN.natDegree ≤ 1779 := degree_unpack _ (by decide : 0<1780)
private theorem degV : vN.natDegree ≤ 1779 := degree_unpack _ (by decide : 0<1780)

theorem seven_degrees : (red qN).natDegree = 1780 ∧ (red pN).natDegree ≤ 1779 := by
  refine ⟨le_antisymm (natDegree_map_le.trans degQ) (le_natDegree_of_ne_zero ?_),
    natDegree_map_le.trans degP⟩
  rw [coeff_map,coeff_unpack,if_pos (by decide)]
  have h : digit 1780 q7 = 1 := by decide +kernel
  rw [h]
  decide

/-- These field coefficients are the shifted 64-bit lanes used by checkBlock. -/
theorem seven_coeff (i : ℕ) (hi : i<3560) :
    (red sN).coeff i = (digit (i+1) k7terms : K) := by
  rw [coeff_map,coeff_unpack,if_pos hi]
  exact congrArg (fun z : ℕ => (z:K)) (by
    rw [Nat.shiftRight_eq_div_pow,digit_succ])

private noncomputable abbrev padN := unpack 3560 pad
private noncomputable abbrev remN := unpack 5400 remnant

attribute [local irreducible] u7 v7 unpack pad

theorem seven_low_coeff (i : ℕ) (hi : i<3560) :
    (red qN * red sN - red pN).coeff i = 0 := by
  have ⟨hr,hp,hzero,hn⟩ := auxiliary_bounds
  have pr := spec hp
  have rr := spec hr
  have e : qN*sN+padN = remN+pN := by
    ext i
    have lo (j : ℕ) : (qN*sN+padN).coeff j < radix := by
      rw [coeff_add]
      have hconv := coeff_mul_le qN sN 1780 prime degQ Qspec.2 Sspec.2 j
      have hb := pr.2 j
      exact lt_of_le_of_lt (Nat.add_le_add hconv hb) (by decide)
    have ro (j : ℕ) : (remN+pN).coeff j < radix := by
      rw [coeff_add]
      have h1 := rr.2 j
      have h2 := Pspec.2 j
      exact lt_of_le_of_lt (Nat.add_le_add h1 h2) (by decide)
    rw [← digit_eval _ lo,← digit_eval _ ro]
    apply congrArg (digit i)
    rw [eval_add,eval_add,eval_mul,Qspec.1,Sspec.1,pr.1,rr.1,Pspec.1]
    unfold remnant
    rw [Nat.sub_add_cancel hn]
  have hrem : ((remN.coeff i : ℕ) : K) = 0 := by
    rw [coeff_unpack,if_pos (by omega : i < 5400)]
    apply from_vanishes (a:=remnant) (n:=3560) _ i hi
    exact original_pade
  have hpad : ((padN.coeff i : ℕ) : K) = 0 := by
    rw [coeff_unpack,if_pos hi]
    exact from_vanishes hzero i hi
  have ee := congrArg (fun f : ℕ[X] => (red f).coeff i) e
  simp only [red,Polynomial.map_add,Polynomial.map_mul,coeff_add,coeff_map,
    Nat.coe_castRingHom,hrem,hpad,add_zero,zero_add] at ee
  rw [coeff_sub,sub_eq_zero]
  simpa only [red,coeff_map,Nat.coe_castRingHom] using ee

theorem seven_pade : X^3560 ∣ red qN * red sN - red pN := by
  apply X_pow_dvd_iff.mpr
  exact seven_low_coeff

theorem seven_coprime : IsCoprime (red qN) (red pN) := by
  let f := uN*pN+vN*qN+C (prime-1)
  have hsmall (i : ℕ) : f.coeff i < radix :=
    coeff_two_products_add_C_lt uN pN vN qN (degU.trans (by decide)) (degV.trans (by decide))
      Uspec.2 Pspec.2 Vspec.2 Qspec.2 i
  have hdeg : f.natDegree ≤ 3559 := by
    have h1 := natDegree_mul_le (p:=uN) (q:=pN)
    have h2 := natDegree_mul_le (p:=vN) (q:=qN)
    have h3 := natDegree_add_le (uN*pN) (vN*qN)
    have h4 := natDegree_add_le (uN*pN+vN*qN) (C (prime-1))
    simp only [natDegree_C, Nat.max_zero] at h4
    have := degU
    have := degV
    have := degP
    have := degQ
    exact h4.trans (h3.trans (max_le (by omega) (by omega)))
  have hz : red f = 0 := by
    ext i
    rw [coeff_map,coeff_zero]
    change (f.coeff i : K) = 0
    by_cases hi : i<3561
    · rw [← digit_eval f hsmall i]
      change (digit i ((uN*pN+vN*qN+C (prime-1)).eval radix) : K) = 0
      simp only [eval_add,eval_mul,eval_C,Uspec.1,Pspec.1,Vspec.1,Qspec.1]
      exact from_vanishes Displacement.bezout_identity i hi
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),Nat.cast_zero]
  have hp : ((prime-1 : ℕ) : K) + 1 = 0 := by
    decide
  refine ⟨red vN, red uN, ?_⟩
  change red vN*red qN + red uN*red pN = 1
  have hpc : C ((prime-1 : ℕ) : K) + (1:K[X]) = 0 := by
    rw [← C_1, ← C_add,hp,C_0]
  change red (uN*pN+vN*qN+C (prime-1))=0 at hz
  simp only [red,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Nat.coe_castRingHom] at hz
  change red uN*red pN+red vN*red qN+C ((prime-1:ℕ):K)=0 at hz
  rw [add_comm]
  calc
    _ = (red uN * red pN + red vN * red qN) + (C ((prime-1 : ℕ) : K) + 1) := by rw [hpc,add_zero]
    _ = 1 := by rw [← add_assoc,hz,zero_add]

end DisplacementPolynomial
