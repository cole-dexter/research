import FlipGraphOrder

/-! Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra. -/

namespace FlipGraph

private theorem slack_of_linear {b r δ h C : ℕ} (_hb : 3≤b) (hr : b<r) (big : 8*C≤b)
    (low : r*(b+1)^2 ≤ h*(b+1+2*δ)) (lin : h ≤ C*(b+r)) : b^2 ≤ 8*C*δ := by
  have add : b+r ≤ 2*r := by omega
  have cadd := Nat.mul_le_mul_left C add
  have order : h ≤ r*(2*C) := by nlinarith only [lin,cadd]
  have scaled := Nat.mul_le_mul_right (b+1+2*δ) order
  have sq : (b+1)^2 ≤ (2*C)*(b+1+2*δ) := by
    apply Nat.le_of_mul_le_mul_left (c:=r)
    · nlinarith only [low,scaled]
    · omega
  have absorb := Nat.mul_le_mul_right b big
  nlinarith only [sq,absorb,big]

private theorem linear_of_slack {b r δ h C : ℕ} (hb : 3≤b)
    (up : h*(b+1+2*δ) ≤ 48*r*(b+1)^2) (gap : b^2 ≤ C*δ) : h ≤ (192*C)*(b+r) := by
  have pos : 0<δ := by
    by_contra! hz
    have zero : δ=0 := by omega
    rw [zero,Nat.mul_zero] at gap
    nlinarith
  have sq : (b+1)^2 ≤ 4*b^2 := by nlinarith
  have t₁ := Nat.mul_le_mul_left (48*r) sq
  have t₂ := Nat.mul_le_mul_left (192*r) gap
  have red_bound : h ≤ (192*C)*r := by
    apply Nat.le_of_mul_le_mul_right (c:=δ)
    · nlinarith only [up,t₁,t₂,Nat.zero_le (h*b),Nat.zero_le h,Nat.zero_le (h*δ)]
    · exact pos
  exact red_bound.trans (Nat.mul_le_mul_left _ (by omega))

/-- On any sequence of admissible pairs with blue degree tending to infinity,
a uniform linear bound on minimum order is equivalent to a uniform quadratic
lower bound on the distance from the red-degree boundary. The eventual
natural constants express the usual big-O/Omega statements. -/
theorem linear_order_iff_quadratic_slack (b r : ℕ → ℕ)
    (admissible : ∀ i, 3≤b i ∧ b i<r i ∧ r i<(b i+1).choose 2)
    (grow : ∀ K : ℕ, ∃ N : ℕ, ∀ i ≥ N, K ≤ b i) :
    (∃ C N : ℕ, ∀ i ≥ N, minOrder (b i) (r i) ≤ C*(b i+r i)) ↔
    ∃ C N : ℕ, ∀ i ≥ N, (b i)^2 ≤ C*((b i+1).choose 2-(r i+1)) := by
  constructor
  · rintro ⟨C,N,h⟩
    obtain ⟨M,g⟩ := grow (8*C)
    refine ⟨8*C,max N M,?_⟩
    intro i hi
    obtain ⟨hb,hr,ha⟩ := admissible i
    have bound := minimum_order_bounds (b i) (r i) hb hr ha
    exact slack_of_linear hb hr (g i (le_trans (le_max_right _ _) hi)) bound.1
      (h i (le_trans (le_max_left _ _) hi))
  · rintro ⟨C,N,h⟩
    refine ⟨192*C,N,?_⟩
    intro i hi
    obtain ⟨hb,hr,ha⟩ := admissible i
    exact linear_of_slack hb (minimum_order_bounds (b i) (r i) hb hr ha).2 (h i hi)

#print axioms linear_order_iff_quadratic_slack

end FlipGraph
