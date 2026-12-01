/-
Definitions shared by the blueprint skeleton: the Laplace kernels of Section 4 of the paper and
the normalised lifted configuration of Section 2.  This file contains definitions only.
-/
import Chenciner.Statement
import Chenciner.Scalar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

open scoped BigOperators
open MeasureTheory

namespace Chenciner

/-! ### Laplace kernels (paper, Section 4, eq. (12)) -/

/-- One-sided Laplace transform `∫_0^∞ ψ(s) e^{-st} ds` of a density `ψ`. -/
noncomputable def laplace (ψ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in Set.Ioi (0 : ℝ), ψ s * Real.exp (-(s * t))

/-- The weight `w(s) = tanh (L s / 2)`. -/
noncomputable def wL (L s : ℝ) : ℝ := Real.tanh (L * s / 2)

/-- `k(t) = ∫ w(s) e^{-st} ds`: the line kernel whose `L`-periodisation is the circular kernel. -/
noncomputable def kK (L : ℝ) : ℝ → ℝ := laplace (wL L)
/-- `U = -k'`. -/
noncomputable def UK (L : ℝ) : ℝ → ℝ := laplace (fun s => s * wL L s)
/-- `A = C - U(·+1)`, with `C(t) = k(t) - k(t+1)`; Laplace density `w p_A`. -/
noncomputable def AK (L : ℝ) : ℝ → ℝ := laplace (fun s => wL L s * pA s)
/-- `B = U - C`; Laplace density `w p_B`. -/
noncomputable def BK (L : ℝ) : ℝ → ℝ := laplace (fun s => wL L s * pB s)
/-- `f_L = A - B/4` (paper (27)). -/
noncomputable def fK (L t : ℝ) : ℝ := AK L t - BK L t / 4
/-- `g_L = B - A/4` (paper (27)). -/
noncomputable def gK (L t : ℝ) : ℝ := BK L t - AK L t / 4
/-- The self-image constant `S = 2 log 2 / L` (paper (15)). -/
noncomputable def Sself (L : ℝ) : ℝ := 2 * Real.log 2 / L
/-- `D = k(1) + S` (paper, before (17)). -/
noncomputable def DK (L : ℝ) : ℝ := kK L 1 + Sself L
/-- The circular kernel in lifted coordinates, `h_L(t) = (π/L) csc(π t / L)`. -/
noncomputable def hper (L t : ℝ) : ℝ := Real.pi / L / Real.sin (Real.pi * t / L)
/-- `-h_L'(t) = (π/L)² cos(π t/L) / sin²(π t/L)`. -/
noncomputable def hperD (L t : ℝ) : ℝ :=
  (Real.pi / L) ^ 2 * Real.cos (Real.pi * t / L) / Real.sin (Real.pi * t / L) ^ 2

/-! ### The normalised lifted configuration (paper, Section 2) -/

/-- A *normalised configuration*: the output of the extremal-pair normalisation of Section 2.

* `x i ∈ [0, L)` are the rescaled angles (`θ_i / δ`, with `L = 2π/δ > 2`), `q i` the rescaled
  masses;
* the anchor `i0` sits at `0` with mass `1`, its nearest neighbour `i1` at `1` (mass `b = q i1`);
* `sep` is the separation property (6) for the whole periodic lift
  `{x i + k L}` (including distinct images of the same body);
* `radial`, `tangential` are the rows (7), written with `|sin|` so that any representative of
  `x j - x i` modulo `L` may be used (the constant factors `π/L`, `(π/L)²` are absorbed). -/
structure NormCfg (n : ℕ) where
  L : ℝ
  x : Fin n → ℝ
  q : Fin n → ℝ
  i0 : Fin n
  i1 : Fin n
  κ : ℝ
  two_lt_L : 2 < L
  x_mem : ∀ i, 0 ≤ x i ∧ x i < L
  q_pos : ∀ i, 0 < q i
  x_i0 : x i0 = 0
  q_i0 : q i0 = 1
  x_i1 : x i1 = 1
  sep : ∀ (i j : Fin n) (k : ℤ), (i ≠ j ∨ k ≠ 0) → max (q i) (q j) ≤ |x i - x j + k * L|
  radial : ∀ i, ∑ j ∈ Finset.univ.erase i, q j / |Real.sin (Real.pi * (x j - x i) / L)| = κ
  tangential : ∀ i, ∑ j ∈ Finset.univ.erase i,
    q j * Real.cos (Real.pi * (x j - x i) / L) /
      (Real.sin (Real.pi * (x j - x i) / L) * |Real.sin (Real.pi * (x j - x i) / L)|) = 0

namespace NormCfg

variable {n : ℕ} (c : NormCfg n)

/-- The mass of the neighbour at `1`. -/
def b : ℝ := c.q c.i1

/-- Distances from the anchor `0` of the lifted atoms to its left: the image `x j - (m+1) L`
of body `j` is at distance `(m+1) L - x j`.  The left source is indexed by `Fin n × ℕ`. -/
def leftT (p : Fin n × ℕ) : ℝ := ((p.2 : ℝ) + 1) * c.L - c.x p.1

/-- Distances from the anchor `1` of the lifted atoms to its right: for a body `j ∉ {i0, i1}` the
images `x j + m L` (`m ≥ 0`), for `j ∈ {i0, i1}` the images `x j + (m+1) L`. -/
noncomputable def rightT (p : Fin n × ℕ) : ℝ :=
  c.x p.1 - 1 + ((p.2 : ℝ) + if p.1 = c.i0 ∨ p.1 = c.i1 then 1 else 0) * c.L

/-- Mass of a lifted atom. -/
def srcQ (p : Fin n × ℕ) : ℝ := c.q p.1

/-- `𝓛_K = ∑_{x < 0} q_x K(-x)`: the left exterior sum of a kernel `K`. -/
noncomputable def Lsum (K : ℝ → ℝ) : ℝ := ∑' p : Fin n × ℕ, c.srcQ p * K (c.leftT p)

/-- `𝓡_K = ∑_{x > 1} q_x K(x - 1)`: the right exterior sum of a kernel `K`. -/
noncomputable def Rsum (K : ℝ → ℝ) : ℝ := ∑' p : Fin n × ℕ, c.srcQ p * K (c.rightT p)

/-- The exponential sum of one period, `P(s) = ∑_i q_i e^{s x_i}`. -/
noncomputable def expSum (s : ℝ) : ℝ := ∑ i, c.q i * Real.exp (s * c.x i)

end NormCfg

end Chenciner
