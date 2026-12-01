import Std.Tactic

/-!
Cole Dexter and GPT 6.2 Astra.

Arithmetic for distance profiles on an isometric ear. In the paper the old
endpoints have distance d ≥ 1 and the ear has length 2*k+h, h ∈ {0,1}.
The formulas for distances come from the graph argument in the manuscript.
This file verifies profile injectivity and the midpoint boundary cases.
Run with Lean 4.33.1: lean Midpoint.lean
-/

namespace EarMidpoint

def vertexRadius (k i : Nat) : Nat := k - i + (i - k)
def edgeRadius (k j : Nat) : Nat := k - (j+1) + (j - k)
def atStart (d len i : Nat) : Nat := min i (d + (len - i))
def edgeAtStart (d len j : Nat) : Nat := min j (d + (len - (j+1)))

theorem vertexProfile {k h d i j : Nat} (hp : h ≤ 1) (hd : 0 < d)
    (hi : i ≤ 2*k+h) (hj : j ≤ 2*k+h)
    (hr : vertexRadius k i = vertexRadius k j)
    (hu : atStart d (2*k+h) i = atStart d (2*k+h) j) : i = j := by
  simp only [vertexRadius, atStart] at *
  omega

theorem edgeProfile {k h d i j : Nat} (hp : h ≤ 1) (hd : 0 < d)
    (hi : i < 2*k+h) (hj : j < 2*k+h)
    (hr : edgeRadius k i = edgeRadius k j)
    (hu : edgeAtStart d (2*k+h) i = edgeAtStart d (2*k+h) j) : i = j := by
  simp only [edgeRadius, edgeAtStart] at *
  omega

theorem vertexBoundary {k h i : Nat} (hp : h ≤ 1)
    (hi : 0 < i) (hj : i < 2*k+h) (ht : k ≤ vertexRadius k i) :
    h = 1 ∧ i = 2*k := by
  unfold vertexRadius at ht
  omega

theorem edgeBoundary {k h i : Nat} (hp : h ≤ 1)
    (hj : i < 2*k+h) (ht : k ≤ edgeRadius k i) : h = 1 ∧ i = 2*k := by
  unfold edgeRadius at ht
  omega

#print axioms vertexProfile
#print axioms edgeProfile
#print axioms vertexBoundary
#print axioms edgeBoundary

end EarMidpoint
