import TriangleGraph
import SpectrumRows
import SpectrumGap

/-! Quadratic-width forbidden bands in the triangle spectrum of every finite regular graph.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace TriangleRegular
open TriangleSpectrum
variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

/-- Write δ = choose(r,2) - c. Twice the deficit of a realizable pair lies
within a quadratic error of an integer multiple of r. -/
theorem unrestricted_graph_bands (r c : ℕ) (hr : 0<r)
    (regular : ∀ v, G.degree v=r) (uniform : ∀ v, trianglesAt G v=c) :
    ∃ x : ℕ, |((2*(r.choose 2-c) : ℕ):ℤ) - ((r*x : ℕ):ℤ)| ≤
      (128*(1+(r.choose 2-c)/r)^2 : ℕ) := by
  let h : IsTriangleRegular G r c := ⟨regular,uniform⟩
  exact uniform_row_bands (closedRow G) r _ hr (regular_card G h)
    (fun x y => closedRow_symm G y x) (regular_rowLoss G h)

/-- For each r≥4096, an explicit missing parameter at deficit at least
r floor(sqrt(r))/256. This holds independently of the order or symmetries of G. -/
theorem unrestricted_gap (r : ℕ) (hr : 4096≤r) :
    r*r.sqrt ≤ 256*gapDeficit r ∧ gapDeficit r ≤ r.choose 2 ∧
    ¬ IsTriangleRegular G r (r.choose 2-gapDeficit r) := by
  obtain ⟨large,feasible,forbidden⟩ := gap_outside_bands r hr
  refine ⟨large,feasible,?_⟩
  intro h
  obtain ⟨x,bands⟩ := unrestricted_graph_bands G r _ (by omega) h.degree_eq h.triangles_eq
  rw [show r.choose 2-(r.choose 2-gapDeficit r)=gapDeficit r by omega] at bands
  exact forbidden x bands

end TriangleRegular
