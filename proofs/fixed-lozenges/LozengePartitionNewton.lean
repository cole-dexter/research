import LozengeSeries
import Mathlib.Tactic.Linarith

namespace LozengeMatching
open Finset PowerSeries
variable {A B : Type*} [DecidableEq A]


private theorem card_le_left {E : Finset (A×B)} {D : Finset A} {S : Finset (A×B)}
    (hD : ∀ e ∈ E, e.1 ∈ D) (hs : S ∈ matchings E) : S.card ≤ D.card := by
  classical
  rw [←card_image_of_injOn (mem_matchings.mp hs).2.1]
  apply card_le_card
  intro a ha
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  exact hD e ((mem_matchings.mp hs).1 he)

theorem marked_coeff (D : Finset A) (E : Finset (A×B)) (hD : ∀ e ∈ E, e.1 ∈ D)
    (k : ℕ) :
    coeff k ((∑ a ∈ D, delRatio (removeLeft E a) E)*signedZ E) =
      ((D.card:ℚ)-k)*coeff k (signedZ E) := by
  classical
  rw [sum_mul]
  simp only [delRatio_mul]
  rw [show (∑ a ∈ D, signedZ (removeLeft E a)) =
      ∑ S ∈ matchings E, ((D.card-S.card : ℕ):PowerSeries ℚ) * (-X)^S.card from
        sum_left_deletions D E hD (-X)]
  simp only [signedZ,partition,map_sum,mul_sum]
  apply sum_congr rfl
  intro S hs
  rw [show ((D.card-S.card : ℕ):PowerSeries ℚ) = C ((D.card-S.card:ℕ):ℚ) by simp,
      coeff_C_mul,signed_monomial]
  by_cases eq : k = S.card
  · rw [if_pos eq,Nat.cast_sub (card_le_left hD hs),eq]
  · simp [eq]

private theorem sign_involution (k i : ℕ) (hi : i ≤ k) :
    (-1:ℚ)^k*(-1)^(k-i) = (-1)^i := by
  rw [←pow_add,show k+(k-i)=2*(k-i)+i by omega,pow_add,pow_mul]
  norm_num

/-- Every matching coefficient satisfies Newton's recurrence for the sums of
vertex-deletion quotient coefficients on the left vertex set. -/
theorem partition_newton (D : Finset A) (E : Finset (A×B)) (hD : ∀ e ∈ E, e.1 ∈ D)
    (k : ℕ) :
    ((k+1 : ℕ):ℚ)*(matchCount E (k+1) : ℚ) =
      ∑ i ∈ range (k+1), (-1:ℚ)^i *
        (∑ a ∈ D, coeff (i+1) (delRatio (removeLeft E a) E)) * (matchCount E (k-i) : ℚ) := by
  classical
  let P := ∑ a ∈ D, delRatio (removeLeft E a) E
  have hp : coeff 0 P = (D.card:ℚ) := by simp [P,delRatio_zero]
  have h := marked_coeff D E hD (k+1)
  change coeff (k+1) (P*signedZ E) = ((D.card:ℚ)-(k+1:ℕ))*coeff (k+1) (signedZ E) at h
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i P*coeff j (signedZ E)),Finset.sum_range_succ'] at h
  simp only [Nat.sub_zero,Nat.succ_sub_succ_eq_sub,hp] at h
  have total : (∑ i ∈ range (k+1), coeff (i+1) P*coeff (k-i) (signedZ E)) =
      -((k+1:ℕ):ℚ)*coeff (k+1) (signedZ E) := by linarith
  calc
    ((k+1 : ℕ):ℚ)*(matchCount E (k+1) : ℚ) =
        (-1:ℚ)^k * (-((k+1:ℕ):ℚ)*coeff (k+1) (signedZ E)) := by
      rw [signedZ_coeff,pow_succ]
      have sq := sign_involution k 0 (Nat.zero_le _)
      simp only [Nat.sub_zero,pow_zero] at sq
      linear_combination ((k+1:ℕ):ℚ)*(matchCount E (k+1):ℚ)*(-sq)
    _ = ∑ i ∈ range (k+1), (-1:ℚ)^i *
         (∑ a ∈ D, coeff (i+1) (delRatio (removeLeft E a) E)) * (matchCount E (k-i) : ℚ) := by
      rw [←total,mul_sum]
      apply sum_congr rfl
      intro i hi
      have hsign := sign_involution k i (Nat.le_of_lt_succ (mem_range.mp hi))
      rw [signedZ_coeff]
      change (-1:ℚ)^k*(coeff (i+1) P*((-1:ℚ)^(k-i)*(matchCount E (k-i):ℚ))) = _
      rw [show (∑ a ∈ D, coeff (i+1) (delRatio (removeLeft E a) E)) = coeff (i+1) P by simp [P]]
      linear_combination coeff (i+1) P * (matchCount E (k-i):ℚ) * hsign

end LozengeMatching
