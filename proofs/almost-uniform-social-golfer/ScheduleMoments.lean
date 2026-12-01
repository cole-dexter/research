/- Cole Dexter and GPT 6.2 Astra. Scheduling constructions and bounds from
   Miller–Valkov–Abel, doi:10.3390/sym18020269. Run the adjacent check.sh. -/
import Mathlib

/-! The numerical obstruction for a schedule on q²−h players.
The hypotheses are the appearance counts obtained by counting full groups
and ordered pairs of full groups. The last hypothesis counts appearances
among the players of a single short group. -/

namespace AlmostUniformSocialGolfer

private theorem product_predecessor (a : ℕ) : a * (a-1) + a = a*a := by
  cases a with
  | zero => decide
  | succ b => simp; ring

/-- Saturation of the first two moments pins every player's full-group
appearance count to either zero or its upper bound. -/
theorem moment_extremes {P : Type*} [Fintype P] (j : P → ℕ) (q k : ℕ)
    (bounded : ∀ x, j x ≤ k+1)
    (first : ∑ x, j x = q*(q+1)*k)
    (second : ∑ x, j x*(j x-1) = q*(q+1)*k^2) :
    ∀ x, j x = 0 ∨ j x = k+1 := by
  have sumEq : (∑ x, j x*j x) = ∑ x, j x*(k+1) := by
    calc
      (∑ x, j x*j x) = ∑ x, (j x*(j x-1) + j x) :=
        Finset.sum_congr rfl fun x _ => (product_predecessor (j x)).symm
      _ = (∑ x, j x*(j x-1)) + ∑ x, j x := Finset.sum_add_distrib
      _ = (∑ x, j x)*(k+1) := by rw [first, second]; ring
      _ = ∑ x, j x*(k+1) := Finset.sum_mul _ _ _
  have pointwise (x : P) : j x*j x = j x*(k+1) :=
    (Finset.sum_eq_sum_iff_of_le
      (s := Finset.univ) (fun i _ => Nat.mul_le_mul_left (j i) (bounded i))).mp
      sumEq x (Finset.mem_univ _)
  intro x
  by_cases hx : j x = 0
  · exact Or.inl hx
  · right
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx) (pointwise x)

/-- At q+1 rounds, the three appearance-count identities force q+1−h
to divide q. The hypotheses use the actual population of q²−h players. -/
theorem divides_of_schedule_moments {q h : ℕ} (hh : h ≤ q)
    (j : Fin (q^2-h) → ℕ) (short : Finset (Fin (q^2-h)))
    (bounded : ∀ x, j x ≤ q+1-h)
    (first : ∑ x, j x = q*(q+1)*(q-h))
    (second : ∑ x, j x*(j x-1) = q*(q+1)*(q-h)^2)
    (on_short : ∑ x ∈ short, j x = q*(q-h)) :
    q+1-h ∣ q := by
  have hc : q+1-h = (q-h)+1 := by omega
  rw [hc] at bounded ⊢
  have extremes := moment_extremes j q (q-h) bounded first second
  have dividesTotal : (q-h)+1 ∣ ∑ x ∈ short, j x := by
    apply Finset.dvd_sum
    intro x _
    rcases extremes x with hx | hx <;> simp [hx]
  rw [on_short] at dividesTotal
  have full := Nat.dvd_mul_left ((q-h)+1) q
  rw [Nat.mul_add_one] at full
  exact (Nat.dvd_add_iff_right dividesTotal).mpr full

end AlmostUniformSocialGolfer
