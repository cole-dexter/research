import Mathlib

namespace MixedHoles

/-- A nonempty row gains at least one occupied site. -/
theorem nonempty_row_gains {A B : Finset ℕ} (ha : A.Nonempty)
    (same : A ⊆ B) (up : ∀ x ∈ A, x + 1 ∈ B) : A.card + 1 ≤ B.card := by
  let m := A.max' ha
  have hm : m ∈ A := Finset.max'_mem A ha
  have hnext : m + 1 ∉ A := by
    intro h
    have hle := Finset.le_max' A (m + 1) h
    change m + 1 ≤ m at hle
    omega
  have sub : insert (m + 1) A ⊆ B := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact up m hm
    · exact same hx
  simpa [hnext] using Finset.card_le_card sub

/-- Enlarging an interval by one while retaining every occupied site and its
successor cannot decrease the occupied fraction. -/
theorem occupied_row_growth {k : ℕ} (A B : Finset ℕ)
    (bounded : A ⊆ Finset.range k) (same : A ⊆ B)
    (up : ∀ x ∈ A, x + 1 ∈ B) :
    (k + 1) * A.card ≤ k * B.card := by
  by_cases ha : A.Nonempty
  · have hg := nonempty_row_gains ha same up
    have hk : A.card ≤ k := by simpa using Finset.card_le_card bounded
    calc
      (k + 1) * A.card = k * A.card + A.card := by ring
      _ ≤ k * A.card + k := Nat.add_le_add_left hk _
      _ = k * (A.card + 1) := by ring
      _ ≤ k * B.card := Nat.mul_le_mul_left _ hg
  · have hempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha
    simp [hempty]

/-- Cross-multiplied monotonicity for the numbers of missing sites. -/
theorem missing_row_growth {k : ℕ} (A B : Finset ℕ)
    (bounded : A ⊆ Finset.range k) (bounded' : B ⊆ Finset.range (k + 1))
    (same : A ⊆ B) (up : ∀ x ∈ A, x + 1 ∈ B) :
    k * ((k + 1) - B.card) ≤ (k + 1) * (k - A.card) := by
  have ha : A.card ≤ k := by simpa using Finset.card_le_card bounded
  have hb : B.card ≤ k + 1 := by simpa using Finset.card_le_card bounded'
  have h : (k + 1) * A.card ≤ k * B.card := occupied_row_growth A B bounded same up
  zify [ha, hb] at h ⊢
  nlinarith only [h]

/-- Once a row has an occupied site, its unnormalized hole count cannot rise. -/
theorem nonempty_row_holes {k : ℕ} {A B : Finset ℕ} (ha : A.Nonempty)
    (same : A ⊆ B) (up : ∀ x ∈ A, x + 1 ∈ B) :
    k + 1 - B.card ≤ k - A.card := by
  have h := nonempty_row_gains ha same up
  omega

end MixedHoles

#print axioms MixedHoles.occupied_row_growth
#print axioms MixedHoles.missing_row_growth
#print axioms MixedHoles.nonempty_row_holes
