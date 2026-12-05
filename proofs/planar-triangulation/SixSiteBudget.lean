import Std

/-! Integer layer budget for the six-site summand with five separated heights.
The geometric compression is proved in the accompanying written note. -/
namespace SixSiteGrowth

/-- List entries record a positive occupied size and the actual cost of its row.
The reserve counts output beyond the final source row. -/
def budget (rows : List (Int × Int)) (reserve : Int) : Int :=
  (rows.map Prod.snd).sum + reserve

def mass (rows : List (Int × Int)) : Int := (rows.map Prod.fst).sum

def price (u : Int) : Int := if u = 1 then 4 else if u = 2 then 5 else 6

def Admissible (reserve : Int) : List (Int × Int) → Prop
  | [] => 0 ≤ reserve
  | (u,c) :: rest =>
    1 ≤ u ∧ price u ≤ c ∧ u ≤ budget rest reserve ∧ Admissible reserve rest

def numerator (g : Int) : Int := (g-3)^2+8

private theorem monotone {a b : Int} (ha : 3 ≤ a) (hab : a ≤ b) :
    numerator a ≤ numerator b := by
  have h := Int.mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ b+a-6 by omega)
  have he : numerator b - numerator a = (b-a)*(b+a-6) := by unfold numerator; grind
  omega

private theorem row_step {g n u : Int} (hn : 12*n ≤ numerator g)
    (hs : g ≤ 4 → n=0) (hu : 1 ≤ u) (hg : u ≤ g) :
    12*(n+u) ≤ numerator (g+price u) := by
  by_cases h1 : u = 1
  · subst u
    simp only [price, if_pos]
    have h : numerator (g+4) = numerator g + 8*g-8 := by unfold numerator; grind
    by_cases low : g ≤ 2
    · have hn0 := hs (by omega)
      have split : g=1 ∨ g=2 := by omega
      rcases split with rfl | rfl <;> simp [hn0, numerator]
    · omega
  by_cases h2 : u = 2
  · subst u
    simp only [price, if_neg (by decide : ¬ (2:Int)=1), if_pos]
    have h : numerator (g+5) = numerator g + 10*g-5 := by unfold numerator; grind
    by_cases low : g ≤ 2
    · have hn0 := hs (by omega)
      have hg2 : g=2 := by omega
      simp [hg2, hn0, numerator]
    · omega
  simp only [price, if_neg h1, if_neg h2]
  have h : numerator (g+6) = numerator g + 12*g := by unfold numerator; grind
  omega

private theorem estimate (rows : List (Int × Int)) (r : Int) (h : Admissible r rows) :
    0 ≤ budget rows r ∧ (budget rows r ≤ 4 → mass rows = 0) ∧
    12*mass rows ≤ numerator (budget rows r) := by
  induction rows with
  | nil =>
    have hr : 0 ≤ r := h
    simpa [budget, mass, numerator] using
      (show 0 ≤ r ∧ (r ≤ 4 → (0:Int)=0) ∧ 0 ≤ (r-3)^2+8 from
        ⟨hr, by simp, by have := Int.sq_nonneg (r-3); omega⟩)
  | cons row tail ih =>
    obtain ⟨u,c⟩ := row
    obtain ⟨hu,hc,hg,ht⟩ := h
    obtain ⟨_,small,bound⟩ := ih ht
    have hp : 4 ≤ price u := by unfold price; split <;> (try split) <;> omega
    have hm : mass ((u,c)::tail) = mass tail + u := by simp [mass]; omega
    have hb : budget ((u,c)::tail) r = budget tail r + c := by simp [budget]; omega
    rw [hm,hb]
    have step := row_step bound small hu hg
    have weak : numerator (budget tail r + price u) ≤ numerator (budget tail r + c) :=
      monotone (by omega) (by omega)
    exact ⟨by omega, by omega, by omega⟩

theorem six_site_layer_bound (rows : List (Int × Int)) (r : Int)
    (h : Admissible r rows) :
    mass rows ≤ ((budget rows r - 3)^2+8)/12 := by
  have hb := (estimate rows r h).2.2
  unfold numerator at hb
  omega

#print axioms six_site_layer_bound
end SixSiteGrowth
