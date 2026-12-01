/-
Blueprint A13 (assembly), made unconditional on Part A: `MainTheorem` follows from the core
statement about normalised configurations (G6), and hence (by G5) from the exponential-sum
identity G3 alone.  Sorry-free: the only missing input is passed as a hypothesis.
-/
import Chenciner.Geometry.Normalise
import Chenciner.Equality.ExpSum

open scoped BigOperators

namespace Chenciner

namespace EqCase

/-- **A13**, from the core theorem G6 (as a hypothesis, needed only for `n ≥ 3`). -/
theorem mainTheorem_of_core
    (hcore : ∀ (n : ℕ) (c : NormCfg n), 3 ≤ n →
      c.L = n ∧ (∀ i, c.q i = 1) ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i, c.x (σ i) = (i : ℝ)) :
    MainTheorem := by
  intro n z m lam h
  rcases Nat.lt_or_ge n 3 with hn | hn
  · exact Geom.main_small (by omega) h
  have key : ∀ (z' : Fin n → ℂ) (c : NormCfg n) (w : ℂ) (a : ℝ), ‖w‖ = 1 →
      (∀ i, m i = a * c.q i) →
      (∀ i, z' i = w * Complex.exp (2 * Real.pi * Complex.I * (c.x i : ℂ) / (c.L : ℂ))) →
      IsRegularEqual z' m := by
    intro z' c w a hw hm hz
    obtain ⟨hL, hq, σ, hσ⟩ := hcore n c hn
    refine ⟨fun i j => by rw [hm i, hm j, hq i, hq j], w, σ, hw, fun i => ?_⟩
    rw [hz (σ i), hσ i, hL]
    push_cast
    rfl
  obtain ⟨c, w, a, hw, -, hm, hz | hz⟩ := Geom.exists_normCfg hn h
  · exact key z c w a hw hm hz
  · exact Geom.isRegularEqual_conj (key _ c w a hw hm hz)

/-- **A13**, from the exponential-sum identity G3 (as a hypothesis) via G5. -/
theorem mainTheorem_of_expSum_eq
    (H : ∀ (n : ℕ) (c : NormCfg n), 3 ≤ n → ∀ s : ℝ, 0 < s →
      c.expSum s * (Real.exp s - 1) = Real.exp (s * c.L) - 1) :
    MainTheorem :=
  mainTheorem_of_core fun n c hn => lattice_of_expSum_eq c (H n c hn)

end EqCase

end Chenciner
