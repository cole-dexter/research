/-
Authors: Cole Dexter and GPT 6.2 Astra (Codex).
Source problem: https://arxiv.org/abs/1812.04117, Conjecture 1.
Verification and scope: see the README in this directory.
-/
import Mathlib

/-! Arithmetic for deleting one layer in the four-point summand argument. -/

namespace PlanarLayers

def energy (M : ℤ) : ℤ := M ^ 2 - 3 * M + 6

/-- Deleting a layer of weight at most half the total leaves enough difference
in the quadratic bound to pay six times its cardinality. -/
theorem delete_bound (M m n : ℤ) (hm : 0 ≤ m) (half : 2*m ≤ M)
    (localBound : 2*n ≤ m*(m-1)) :
    6*n + energy (M-m) ≤ energy M := by
  unfold energy
  nlinarith [mul_nonneg hm (sub_nonneg.mpr half)]

/-- Subtraction-free natural-number statement for the same deletion. -/
theorem delete_bound_nat {M m n : ℕ} (half : 2*m ≤ M)
    (localBound : 2*n ≤ m*(m-1)) :
    6*n + (M-m)^2 + 3*m ≤ M^2 := by
  have hle : m ≤ M := by omega
  have hm : m*(m-1)+m = m*m := by
    cases m with
    | zero => decide
    | succ k => simp; ring
  have hLoc : 2*n + m ≤ m*m := by omega
  have hLoc' : 2*(n:ℤ) + m ≤ (m:ℤ)*m := by exact_mod_cast hLoc
  have half' : 2*(m:ℤ) ≤ (M:ℤ) := by exact_mod_cast half
  zify [hle]
  nlinarith [mul_nonneg (Int.natCast_nonneg m) (sub_nonneg.mpr half')]

/-- Two or more remaining layers of size at least k−2 cannot fit within a total
of k−1 when k≥4. This only requires the number of remaining layers. -/
theorem no_large_remaining_layers {ι : Type*} (s : Finset ι) (f : ι → ℤ) (k : ℤ)
    (hk : 4 ≤ k) (hcard : 2 ≤ s.card) (lower : ∀ i ∈ s, k-2 ≤ f i)
    (upper : ∑ i ∈ s, f i ≤ k-1) : False := by
  have bound := Finset.sum_le_sum lower
  simp only [Finset.sum_const, nsmul_eq_mul] at bound
  have card' : (2 : ℤ) ≤ s.card := by exact_mod_cast hcard
  nlinarith [mul_nonneg (sub_nonneg.mpr card') (show 0 ≤ k-2 by omega)]

/-- Minimality of the peak triangular cost k and the total drop bound force
each layer to have cost at least k−2, provided k≥4. -/
theorem remaining_cost_lower (k h n f : ℤ) (hk : 4 ≤ k) (hf : 0 ≤ f)
    (minimal : (k-1)*(k-2) < 2*h) (drop : h ≤ n+(k-1))
    (tri : 2*n ≤ f*(f-1)) : k-2 ≤ f := by
  by_contra! bad
  have hle : f ≤ k-3 := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ k+f-4 by omega)]

/-- A unique nondecreasing step leaves q−1 strictly decreasing steps.
Their integral costs are positive. The large-k lower bounds and the total
budget are precisely the consequences needed to rule the configuration out. -/
theorem no_unique_rise_four_or_more {q : ℕ} (f : Fin (q-1) → ℤ) (k : ℤ)
    (hq : 4 ≤ q) (positive : ∀ i, 1 ≤ f i)
    (lower : 4 ≤ k → ∀ i, k-2 ≤ f i)
    (upper : ∑ i, f i ≤ k-1) : False := by
  by_cases hk : 4 ≤ k
  · apply no_large_remaining_layers Finset.univ f k hk _ (fun i _ => lower hk i) upper
    simpa only [Finset.card_univ, Fintype.card_fin] using (show 2 ≤ q-1 by omega)
  · have bound := Finset.sum_le_sum (s := Finset.univ)
        (f := fun _ : Fin (q-1) => (1 : ℤ)) (g := f) (fun i _ => positive i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at bound
    omega

end PlanarLayers
