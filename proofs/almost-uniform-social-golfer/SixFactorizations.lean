/- Cole Dexter and GPT 6.2 Astra. Scheduling constructions and bounds from
   Miller–Valkov–Abel, doi:10.3390/sym18020269. Run the adjacent check.sh. -/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.NormNum

/-! Direct finite enumeration of the perfect matchings and one-factorizations
of the undirected complete graph on six labeled vertices. -/

namespace AlmostUniformSocialGolfer.SixVertex

abbrev Vertex := Fin 6
abbrev Edge := Finset Vertex
abbrev Matching := Finset Edge
abbrev Factorization := Finset Matching

/-- The fifteen two-element vertex subsets. -/
def edges : Finset Edge := Finset.univ.powersetCard 2

/-- Three edges cover all six vertices exactly when they form a perfect matching. -/
def matchings : Finset Matching :=
  (edges.powersetCard 3).filter (fun M => M.biUnion id = Finset.univ)

/-- Five perfect matchings covering all edges form a one-factorization: since
    there are fifteen edges and fifteen incidences, none can be repeated. -/
def factorizations : Finset Factorization :=
  (matchings.powersetCard 5).filter (fun F => F.biUnion id = edges)

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem matchings_card : matchings.card = 15 := by decide +kernel

theorem factorizations_card : factorizations.card = 6 := by decide +kernel

theorem intersection_check :
    ∀ F ∈ factorizations, ∀ G ∈ factorizations, F ≠ G → (F ∩ G).card = 1 := by
  -- Iterate over the six members rather than over all iterated powersets.
  exact of_decide_eq_true (by decide +kernel)

#print axioms intersection_check
end AlmostUniformSocialGolfer.SixVertex
