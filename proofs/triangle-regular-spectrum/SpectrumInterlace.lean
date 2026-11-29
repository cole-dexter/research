import TriangleSpectrum

/-! Missing integer parameters between the deficits of consecutive clique products.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular
open TriangleSpectrum

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

/-- For every index in the stated range, the two adjacent clique-product deficits
enclose a valid parameter that is impossible for arbitrary finite simple graphs. -/
theorem interlaced_forbidden (r k : ℕ) (hr : 4096*(k+1)^2 ≤ r) :
    k*(r-k) < r*k+r/4 ∧ r*k+r/4 < (k+1)*(r-(k+1)) ∧
    r*k+r/4 ≤ r.choose 2 ∧ ¬ IsTriangleRegular G r (r.choose 2-(r*k+r/4)) := by
  obtain ⟨lo,hi,far⟩ := interlaced_gap r k hr
  have bound : r*k+r/4 ≤ r.choose 2 := by
    have hs : k+1 ≤ (k+1)^2 := by nlinarith
    have hl : 2*(k+1) ≤ r-1 := by omega
    have hz := Nat.mul_le_mul_left r hl
    rw [show r*(2*(k+1))=2*((k+1)*r) by ring] at hz
    have rr := Nat.mul_le_mul_left (k+1) (Nat.sub_le r (k+1))
    rw [Nat.choose_two_right]
    omega
  refine ⟨lo,hi,bound,?_⟩
  intro h
  have pos : 0<r := by
    have : 1≤(k+1)^2 := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨x,near⟩ := unrestricted_graph_bands G r _ pos h.degree_eq h.triangles_eq
  rw [show r.choose 2-(r.choose 2-(r*k+r/4))=r*k+r/4 by omega] at near
  exact far x near

end TriangleRegular
