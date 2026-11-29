import LozengeMatching
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring

/-! Formal matching partition and vertex-deletion quotients.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace LozengeMatching
open Finset PowerSeries
variable {A B : Type*} [DecidableEq A] [DecidableEq B]

noncomputable def signedZ (E : Finset (A×B)) : PowerSeries ℚ :=
  partition E (-X)

noncomputable def matchCount (E : Finset (A×B)) (k : ℕ) : ℕ :=
  ((matchings E).filter fun S => S.card=k).card

omit [DecidableEq A] [DecidableEq B] in
theorem signed_monomial (k j : ℕ) :
    coeff k ((-X : PowerSeries ℚ)^j) = if k=j then (-1:ℚ)^k else 0 := by
  rw [show (-X : PowerSeries ℚ) = C (-1:ℚ)*X by simp, mul_pow,←map_pow,coeff_C_mul,coeff_X_pow]
  split <;> simp_all

omit [DecidableEq A] [DecidableEq B] in
theorem signedZ_coeff (E : Finset (A×B)) (k : ℕ) :
    coeff k (signedZ E) = (-1:ℚ)^k * (matchCount E k : ℚ) := by
  classical
  simp only [signedZ,partition,map_sum,signed_monomial]
  simp [matchCount,eq_comm (a:=k), ←Finset.sum_filter, mul_comm]

omit [DecidableEq A] [DecidableEq B] in
private theorem empty_matching (E : Finset (A×B)) : (∅ : Finset (A×B)) ∈ matchings E := by
  simp [IsMatching]

omit [DecidableEq A] [DecidableEq B] in
theorem matchCount_zero (E : Finset (A×B)) : matchCount E 0=1 := by
  classical
  have h : (matchings E).filter (fun S => S.card=0) = {∅} := by
    ext S
    simp only [mem_filter,card_eq_zero,mem_singleton]
    exact ⟨And.right,fun e => ⟨e ▸ empty_matching E,e⟩⟩
  unfold matchCount
  rw [h,card_singleton]

omit [DecidableEq A] [DecidableEq B] in
theorem signedZ_unit (E : Finset (A×B)) : constantCoeff (signedZ E)=1 := by
  rw [←coeff_zero_eq_constantCoeff_apply,signedZ_coeff,matchCount_zero]
  simp

noncomputable def inverseZ (E : Finset (A×B)) := invOfUnit (signedZ E) 1

omit [DecidableEq A] [DecidableEq B] in
theorem mul_inverseZ (E : Finset (A×B)) : signedZ E * inverseZ E = 1 :=
  mul_invOfUnit _ _ (signedZ_unit E)

noncomputable def delRatio (E' E : Finset (A×B)) := signedZ E' * inverseZ E

omit [DecidableEq A] [DecidableEq B] in
theorem delRatio_mul (E' E : Finset (A×B)) : delRatio E' E * signedZ E = signedZ E' := by
  rw [delRatio,mul_right_comm,mul_assoc,mul_inverseZ,mul_one]

omit [DecidableEq A] [DecidableEq B] in
theorem delRatio_zero (E' E : Finset (A×B)) : coeff 0 (delRatio E' E) = 1 := by
  simp [delRatio,inverseZ,coeff_zero_eq_constantCoeff_apply,signedZ_unit]

private theorem delRatio_step (E R row : Finset (A×B))
    (split : signedZ E = signedZ R - X * (∑ e ∈ row, signedZ (removeEnds E e.1 e.2))) :
    (1 - X * (∑ e ∈ row, delRatio (removeEnds E e.1 e.2) R)) * delRatio R E = 1 := by
  classical
  let grandchildren := ∑ e ∈ row, signedZ (removeEnds E e.1 e.2)
  have combined : (∑ e ∈ row, delRatio (removeEnds E e.1 e.2) R) = grandchildren*inverseZ R := by
    simp [delRatio,grandchildren,sum_mul]
  rw [combined,delRatio]
  calc
    _ = (signedZ R-X*grandchildren*(signedZ R*inverseZ R))*inverseZ E := by ring
    _ = 1 := by rw [mul_inverseZ,mul_one,←split,mul_inverseZ]

theorem delRatio_left_step (E : Finset (A×B)) (a : A) :
    (1 - X * (∑ e ∈ E.filter (fun e => e.1=a),
      delRatio (removeEnds E e.1 e.2) (removeLeft E a))) *
        delRatio (removeLeft E a) E = 1 := by
  apply delRatio_step
  rw [mul_sum, sub_eq_add_neg,←sum_neg_distrib]
  exact (partition_delete E a (-X : PowerSeries ℚ)).trans (by simp [signedZ])

theorem delRatio_right_step (E : Finset (A×B)) (b : B) :
    (1 - X * (∑ e ∈ E.filter (fun e => e.2=b),
      delRatio (removeEnds E e.1 e.2) (removeRight E b))) *
        delRatio (removeRight E b) E = 1 := by
  apply delRatio_step
  rw [mul_sum, sub_eq_add_neg,←sum_neg_distrib]
  exact (partition_delete_right E b (-X : PowerSeries ℚ)).trans (by simp [signedZ])

end LozengeMatching
