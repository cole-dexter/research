/-
Authors: Cole Dexter and GPT 6.2 Astra (Codex).
Source problem: https://arxiv.org/abs/1812.04117, Conjecture 1.
Verification and scope: see the README in this directory.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-! Traversal bounds for finite lists of occupied planar layers. -/
namespace CyclicLayers

abbrev Layer := ℤ × ℤ

/-- Each entry records the next occupancy and the cost allowed for reaching it. -/
def Walk : ℤ → List Layer → ℤ → Prop
  | p, [], z => p = z
  | p, c :: L, z => p ≤ c.1 + c.2 ∧ Walk c.1 L z

theorem walk_append_iff {p z : ℤ} (A B : List Layer) :
    Walk p (A ++ B) z ↔ ∃ mid, Walk p A mid ∧ Walk mid B z := by
  induction A generalizing p with
  | nil => simp [Walk]
  | cons c A ih =>
    simp only [List.cons_append, Walk, ih]
    constructor
    · rintro ⟨h, mid, before, after⟩
      exact ⟨mid, ⟨h, before⟩, after⟩
    · rintro ⟨mid, ⟨h, before⟩, after⟩
      exact ⟨h, mid, before, after⟩

theorem walk_lower_start {p q z : ℤ} {L : List Layer} (h : Walk p L z) (ne : L ≠ [])
    (hp : q ≤ p) : Walk q L z := by
  cases L with
  | nil => exact (ne rfl).elim
  | cons c L => exact ⟨hp.trans h.1, h.2⟩

theorem walk_end_unique {p p' : ℤ} {L : List Layer} {q : ℤ}
    (a : Walk p L q) (b : Walk p L p') : q = p' := by
  induction L generalizing p with
  | nil => exact a.symm.trans b
  | cons c L ih => exact ih a.2 b.2

private theorem nonneg_cost_sum (L : List Layer) (pos : ∀ c ∈ L, 0 ≤ c.2) :
    0 ≤ (L.map Prod.snd).sum := by
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (pos c List.mem_cons_self) (ih (fun d hd => pos d (List.mem_cons_of_mem _ hd)))

theorem walk_drop_bound {h z : ℤ} {L : List Layer} (w : Walk h L z) (pos : ∀ c ∈ L, 0 ≤ c.2) :
    ∀ c ∈ L, h ≤ c.1 + (L.map Prod.snd).sum := by
  induction L generalizing h with
  | nil => simp
  | cons a L ih =>
    intro c hc
    have nonnegTail : ∀ d ∈ L, 0 ≤ d.2 := fun d hd => pos d (List.mem_cons_of_mem _ hd)
    have step := w.1
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · linarith [nonneg_cost_sum L nonnegTail]
    · linarith [ih w.2 nonnegTail c hc]

#print axioms walk_drop_bound
end CyclicLayers
