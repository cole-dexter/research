import LozengeCoordinates
import LozengeReciprocal
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Formal-series interpretation of the deletion sampler

Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra.

The sampler need only satisfy the deletion identity at reachable states.
Its child list, multiplicities and deletion histories are those of the
original integer-board implementation.
-/

namespace Lozenge
open PowerSeries

private theorem ps_reciprocal (S F : PowerSeries ℚ) (h : (1-X*S)*F=1) :
    coeff 0 F = 1 ∧ ∀ j, coeff (j+1) F =
        ∑ i ∈ Finset.range (j+1), coeff i S * coeff (j-i) F := by
  have eq : F = 1 + X*(S*F) := by
    rw [sub_mul,one_mul,mul_assoc] at h
    exact sub_eq_iff_eq_add.mp h
  constructor
  · rw [eq,coeff_zero_eq_constantCoeff,map_add,map_one,map_mul,constantCoeff_X,zero_mul,add_zero]
  · intro j
    have xcoef : coeff (j+1) (X*(S*F)) = coeff j (S*F) := by
      simpa only [pow_one] using coeff_X_pow_mul (S*F) 1 j
    conv_lhs => rw [eq]
    rw [map_add,coeff_one,if_neg (by omega : ¬j+1=0),zero_add,xcoef,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => coeff i S * coeff k F)]

private theorem fold_len {A : Type*} (l : List A) (f : A → List ℕ) (k : ℕ)
    (hf : ∀ a, (f a).length=k) (acc : List ℕ) (ha : acc.length=k) :
    (l.foldl (fun row a => List.zipWith (·+·) row (f a)) acc).length=k := by
  induction l generalizing acc with
  | nil => exact ha
  | cons a l ih =>
    exact ih _ (by simp [ha,hf a])

/-- Every sampled coefficient agrees with the corresponding formal series
when the deletion identity holds on the states reached by the sampler. -/
theorem ratio_series_spec (n : ℕ) (F : ℕ → List ℕ → PowerSeries ℚ)
    (ok : ℕ → List ℕ → Prop)
    (next_ok : ∀ v D, ok v D → ∀ w ∈ (neighbors n v).filter (fun w => !(D.contains w)), ok w (v::D))
    (rec : ∀ v D, ok v D →
        (1-X*(((neighbors n v).filter (fun w => !(D.contains w))).map (fun w => F w (v::D))).sum) *
          F v D = 1)
    (d v : ℕ) (D : List ℕ) (h : ok v D) :
    ∀ i, i≤d → ((ratio n v D d)[i]! : ℚ) = coeff i (F v D) := by
  induction d generalizing v D with
  | zero =>
    intro i hi
    obtain rfl : i=0 := by omega
    simpa [ratio] using (ps_reciprocal _ _ (rec v D h)).1.symm
  | succ d ih =>
    let ws := (neighbors n v).filter (fun w => !(D.contains w))
    let f := fun w => ratio n w (v::D) d
    let z := List.replicate (d+1) (0:ℕ)
    let row := ws.foldl (fun acc w => List.zipWith (·+·) acc (f w)) z
    let S : PowerSeries ℚ := (ws.map (fun w => F w (v::D))).sum
    have hf (w) : (f w).length=d+1 := ratio_length ..
    have hz : z.length=d+1 := by simp [z]
    have hlen : row.length=d+1 := fold_len ws f (d+1) hf z hz
    have hs : (1-X*S)*F v D=1 := rec v D h
    have computed (i : ℕ) (hi : i<d+1) : (row[i]! : ℚ) = coeff i S := by
      have iz : z[i]! = 0 := by
        rw [getElem!_pos z i (by omega : i<z.length)]
        exact List.getElem_replicate _
      have ids := sum_fold_at ws f (d+1) i hi hf z hz
      change row[i]! = _ at ids
      rw [ids,iz,zero_add,Nat.cast_list_sum]
      change _ = coeff i ((ws.map (fun w => F w (v::D))).sum)
      rw [map_list_sum]
      congr 1
      simp only [List.map_map]
      apply List.map_congr_left
      intro w hw
      exact ih w (v::D) (next_ok v D h w hw) i (by omega)
    apply reciprocalRev_spec row (d+1) (fun i => coeff i S) (fun i => coeff i (F v D))
      hlen.ge computed (ps_reciprocal _ _ hs).1
    exact fun j _ => (ps_reciprocal _ _ hs).2 j

end Lozenge
