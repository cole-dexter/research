import Mathlib

/-!
Cole Dexter and GPT 6.2 Astra, 2026.
A change of orthonormal basis mixes spectral placements with doubly stochastic
weights. The final theorem takes concavity of the chosen objective as input.
The entropy concavity and local spectral basis are identified in the manuscript.
-/

open Matrix
namespace EntropyRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def bornWeights (U : Matrix ι ι ℂ) : Matrix ι ι ℝ :=
  fun i j => Complex.normSq (U i j)

/-- Squared transition amplitudes of an arbitrary unitary are doubly stochastic. -/
theorem born_doublyStochastic {U : Matrix ι ι ℂ} (hu : U ∈ Matrix.unitaryGroup ι ℂ) :
    bornWeights U ∈ doublyStochastic ℝ ι := by
  refine mem_doublyStochastic_iff_sum.mpr ⟨fun i j => Complex.normSq_nonneg _, ?_, ?_⟩
  · intro i
    have h := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) (Matrix.mem_unitaryGroup_iff.mp hu)
    simpa [bornWeights, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Complex.mul_conj, Complex.re_sum] using h
  · intro j
    have h := congrArg (fun M : Matrix ι ι ℂ => (M j j).re) (Matrix.mem_unitaryGroup_iff'.mp hu)
    simpa [bornWeights, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      mul_comm, Complex.mul_conj, Complex.re_sum] using h

/-- A lower bound on all spectral placements passes to the Born-weight matrix
for any objective concave on the doubly stochastic polytope. -/
theorem placement_lower_bound {U : Matrix ι ι ℂ} (hu : U ∈ Matrix.unitaryGroup ι ℂ)
    (F : Matrix ι ι ℝ → ℝ) (hF : ConcaveOn ℝ (doublyStochastic ℝ ι) F)
    {v : ℝ} (hperm : ∀ σ : Equiv.Perm ι, v ≤ F (σ.permMatrix ℝ)) :
    v ≤ F (bornWeights U) := by
  have h := born_doublyStochastic hu
  change bornWeights U ∈ (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)) at h
  rw [doublyStochastic_eq_convexHull_permMatrix] at h
  have hs : {σ.permMatrix ℝ | σ : Equiv.Perm ι} ⊆
      (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)) := by
    rintro M ⟨σ, rfl⟩
    exact permMatrix_mem_doublyStochastic
  obtain ⟨_, ⟨σ, rfl⟩, hσ⟩ := hF.exists_le_of_mem_convexHull hs h
  exact (hperm σ).trans hσ

#print axioms born_doublyStochastic
#print axioms placement_lower_bound
end EntropyRank
