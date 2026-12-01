/-
Authors: Cole Dexter and GPT 6.2 Astra (Codex).
Source problem: https://arxiv.org/abs/1812.04117, Conjecture 1.
Verification and scope: see the README in this directory.
-/
import RowPathComplete

namespace RowBrunnMinkowski

private theorem path_linear_left {r s} (p : GridPath r s) (u v d : ℕ → ℝ) :
    p.score (fun i => 2*u i + d i) (fun j => 2*v j) =
        2 * p.score u v + p.score d (fun _ => 0) := by
  induction p with
  | origin => simp [GridPath.score]
  | east p ih => simp only [GridPath.score, ih]; ring
  | north p ih => simp only [GridPath.score, ih]; ring

private theorem trap_double_add (u d : ℕ → ℝ) (r : ℕ) :
    trap (fun i => 2*u i+d i) r = 2*trap u r + trap d r := by
  unfold trap
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Each additional miss charged to the first summand occurs once in its
trapezoidal profile and once per vertical crossing in the same row. -/
theorem row_bound_of_path_defects {r s : ℕ} (hr : 0<r) (hs : 0<s) (u v d : ℕ → ℝ) {b : ℝ}
    (geometric : ∀ p : GridPath r s,
       2*p.score u v + trap d r + (p.colVisits.map d).sum ≤ b) :
    (1+(s:ℝ)/r)*(2*trap u r + trap d r) + (1+(r:ℝ)/s)*(2*trap v s) ≤ b := by
  have h := row_bound_of_all_paths hr hs (fun i => 2*u i + d i) (fun j => 2*v j) (b := b) (by
    intro p
    rw [path_linear_left, path_score p d (fun _ => 0)]
    simpa [trap, add_assoc] using geometric p)
  rw [trap_double_add] at h
  have double : trap (fun j => 2*v j) s = 2*trap v s := by
    simpa [trap] using trap_double_add v (fun _ => 0) s
  rwa [double] at h

#print axioms row_bound_of_path_defects
end RowBrunnMinkowski
