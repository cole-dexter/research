import Mathlib.Tactic

/-! The cardinality estimate for a summand supported on its boundary. A history
lists all occupied and unoccupied levels of the Laurent filtration, including
output-only levels after the last occupied input. -/
namespace PlanarTriangulation.BoundaryLayer

/-- The input dimension and the increase in dimension at one level. -/
structure Layer where
  mass : ℕ
  charge : ℝ

def totalMass : List Layer → ℝ
  | [] => 0
  | head :: tail => (head.mass : ℝ) + totalMass tail

def budget : List Layer → ℝ
  | [] => 0
  | head :: tail => head.charge + budget tail

/-- Positive levels pay the smaller of the two curve bounds and require at least
their input mass in *strictly later* charges. An empty input level can still
carry nonnegative charge, in particular after the final occupied level. -/
def Feasible (a : ℝ) : List Layer → Prop
  | [] => True
  | head :: tail =>
      0 ≤ head.charge ∧
      (0 < head.mass →
        min (2*a-4) (a-1+head.mass) ≤ head.charge ∧
        (head.mass : ℝ) ≤ budget tail) ∧
      Feasible a tail

private theorem square_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x^2 ≤ y^2 := (sq_le_sq₀ hx (hx.trans hxy)).2 hxy

private theorem single {a u g : ℝ} (ha : 8 ≤ a) (hu : 1 ≤ u)
    (hg : u + min (2*a-4) (a-1+u) ≤ g) :
    16*(a-2)*u ≤ (2*g-a)^2 := by
  rcases le_total (2*a-4) (a-1+u) with cap | short
  · rw [min_eq_left cap] at hg
    have h := square_mono (x := 2*u+2*(a-2)) (y := 2*g-a) (by linarith) (by linarith)
    nlinarith only [h, sq_nonneg (u-(a-2))]
  · rw [min_eq_right short] at hg
    have h := square_mono (x := a-2+4*u) (y := 2*g-a) (by linarith) (by linarith)
    nlinarith only [h, sq_nonneg (a-2-4*u)]

private theorem step {a u t c : ℝ} (ha : 8 ≤ a) (hu : 1 ≤ u)
    (ht : a+1 ≤ t) (hreserve : u ≤ t)
    (hcost : min (2*a-4) (a-1+u) ≤ c) :
    (2*t-a)^2 + 16*(a-2)*u ≤ (2*(t+c)-a)^2 := by
  rcases le_total (2*a-4) (a-1+u) with cap | short
  · rw [min_eq_left cap] at hcost
    have h := square_mono (x := 2*(t+(2*a-4))-a) (y := 2*(t+c)-a)
      (by linarith) (by linarith)
    have hprod := mul_nonneg (show 0 ≤ a-2 by linarith) (show 0 ≤ 2*(t-u)+a-4 by linarith)
    nlinarith only [h, hprod]
  · rw [min_eq_right short] at hcost
    have h := square_mono (x := 2*(t+(a-1+u))-a) (y := 2*(t+c)-a)
      (by linarith) (by linarith)
    have hprod := mul_le_mul
      (show 2*u ≤ a-1+u by linarith)
      (show 2*(a-2) ≤ 2*t+(a-1+u)-a by linarith)
      (show 0 ≤ 2*(a-2) by linarith)
      (show 0 ≤ a-1+u by linarith)
    nlinarith only [h, hprod]

private theorem mass_nonneg (layers : List Layer) : 0 ≤ totalMass layers := by
  induction layers with
  | nil => simp [totalMass]
  | cons head tail ih =>
    exact add_nonneg (Nat.cast_nonneg _) ih

/-- The complete induction for a nonempty input. This permits arbitrary slack
in each actual charge and any placement of zero-mass input levels. -/
theorem squared_envelope {a : ℝ} (ha : 8 ≤ a) (layers : List Layer)
    (feasible : Feasible a layers) (occupied : 0 < totalMass layers) :
    a+1 ≤ budget layers ∧ 16*(a-2)*totalMass layers ≤ (2*budget layers-a)^2 := by
  induction layers with
  | nil => simp [totalMass] at occupied
  | cons head tail ih =>
    obtain ⟨hc, headRule, tailRule⟩ := feasible
    change 0 < (head.mass : ℝ) + totalMass tail at occupied
    change a+1 ≤ head.charge + budget tail ∧
      16*(a-2)*((head.mass : ℝ) + totalMass tail) ≤ (2*(head.charge + budget tail)-a)^2
    by_cases hz : head.mass = 0
    · simp [hz] at occupied ⊢
      obtain ⟨ht,hs⟩ := ih tailRule occupied
      refine ⟨by linarith, hs.trans ?_⟩
      apply square_mono <;> linarith
    · have hn : 0 < head.mass := Nat.pos_of_ne_zero hz
      have hu : 1 ≤ (head.mass : ℝ) := by exact_mod_cast hn
      obtain ⟨hcost, hreserve⟩ := headRule hn
      have mincost : a ≤ min (2*a-4) (a-1+head.mass) := le_min (by linarith) (by linarith)
      refine ⟨by linarith, ?_⟩
      by_cases htail : 0 < totalMass tail
      · obtain ⟨ht,hs⟩ := ih tailRule htail
        have hincr := step ha hu ht hreserve hcost
        nlinarith only [hs, hincr]
      · have empty : totalMass tail = 0 := le_antisymm (le_of_not_gt htail) (mass_nonneg tail)
        rw [empty, add_zero]
        apply single ha hu
        linarith

/-- Square-root version in the notation of the planar cardinality estimate. -/
theorem growth_lower_bound {a : ℝ} (ha : 8 ≤ a) (layers : List Layer)
    (feasible : Feasible a layers) (occupied : 0 < totalMass layers) :
    a/2 + 2*Real.sqrt ((a-2)*totalMass layers) ≤ budget layers := by
  obtain ⟨hbudget, hsq⟩ := squared_envelope ha layers feasible occupied
  have hnonneg : 0 ≤ (a-2)*totalMass layers := mul_nonneg (by linarith) occupied.le
  have hroot : 0 ≤ 4*Real.sqrt ((a-2)*totalMass layers) := by positivity
  have hleft : (4*Real.sqrt ((a-2)*totalMass layers))^2 ≤ (2*budget layers-a)^2 := by
    rw [mul_pow, Real.sq_sqrt hnonneg]
    nlinarith only [hsq]
  have h := (sq_le_sq₀ hroot (show 0 ≤ 2*budget layers-a by linarith)).1 hleft
  linarith

#print axioms squared_envelope
#print axioms growth_lower_bound
end PlanarTriangulation.BoundaryLayer
