/- Cole Dexter and GPT 6.2 Astra. Companion to Alfuraidan–Algarni–Echi,
   doi:10.1051/ita/2026020, §6. Rebuild with proofs/three-run-edit-gap/check.sh. -/
import Mathlib.Data.List.OfFn
import Mathlib.Order.Fin.Finset
import Mathlib.Tactic.SplitIfs

namespace ThreeRunGap

variable {α : Type*}

/-- One insertion, deletion, or substitution at an arbitrary position. -/
inductive EditStep : List α → List α → Prop
  | insert (a : α) (s : List α) : EditStep s (a :: s)
  | delete (a : α) (s : List α) : EditStep (a :: s) s
  | replace {a b : α} (h : a ≠ b) (s : List α) : EditStep (a :: s) (b :: s)
  | under (a : α) {s t : List α} (e : EditStep s t) : EditStep (a :: s) (a :: t)

/-- A script of exactly the indicated number of single-symbol edits. -/
inductive EditScript : List α → List α → ℕ → Prop
  | nil (s : List α) : EditScript s s 0
  | snoc {s t u k} (p : EditScript s t k) (e : EditStep t u) : EditScript s u (k+1)

theorem EditScript.prefix {s t : List α} {k : ℕ} (p : EditScript s t k) (a : α) :
    EditScript (a::s) (a::t) k := by
  induction p with
  | nil => exact .nil _
  | snoc _ e ih => exact .snoc ih (.under a e)

variable [DecidableEq α]

def letterCost (a b : α) : ℕ := if a = b then 0 else 1

/-- A sequence of ordered paired characters and gaps. -/
inductive AlignmentPath : List α → List α → ℕ → Prop
  | nil : AlignmentPath [] [] 0
  | left {s t k} (a : α) (p : AlignmentPath s t k) : AlignmentPath (a::s) t (k+1)
  | right {s t k} (b : α) (p : AlignmentPath s t k) : AlignmentPath s (b::t) (k+1)
  | pair {s t k} (a b : α) (p : AlignmentPath s t k) :
      AlignmentPath (a::s) (b::t) (k + letterCost a b)

theorem AlignmentPath.identity (s : List α) : AlignmentPath s s 0 := by
  induction s with
  | nil => exact .nil
  | cons a _ ih => simpa [letterCost] using AlignmentPath.pair a a ih

theorem EditStep.toPath {s t : List α} (e : EditStep s t) : AlignmentPath s t 1 := by
  induction e with
  | insert a s => exact .right a (.identity s)
  | delete a s => exact .left a (.identity s)
  | @replace a b h s => simpa [letterCost, h] using AlignmentPath.pair a b (.identity s)
  | under a _ ih => simpa [letterCost] using AlignmentPath.pair a a ih

private theorem triLetter (a b c : α) : letterCost a c ≤ letterCost a b + letterCost b c := by
  simp only [letterCost]
  split_ifs <;> simp_all

/-- Compose two monotone alignments, dropping columns with two gaps. -/
theorem AlignmentPath.compose {s t u : List α} {k l : ℕ}
    (p : AlignmentPath s t k) (q : AlignmentPath t u l) :
    ∃ z ≤ k+l, AlignmentPath s u z := by
  induction p generalizing u l with
  | nil => exact ⟨_, by omega, q⟩
  | left a _ ih =>
    obtain ⟨z, hz, h⟩ := ih q
    exact ⟨_, by omega, .left a h⟩
  | @right s t k b p ih =>
    generalize he : b :: t = t' at q
    induction q with
    | nil => contradiction
    | left a q _ =>
      cases he
      obtain ⟨z,hz,h⟩ := ih q
      exact ⟨_, by omega, h⟩
    | right a q iq =>
      obtain ⟨z,hz,h⟩ := iq he
      exact ⟨_, by omega, .right a h⟩
    | pair a c q _ =>
      cases he
      obtain ⟨z,hz,h⟩ := ih q
      exact ⟨_, by omega, .right c h⟩
  | @pair s t k a b p ih =>
    generalize he : b :: t = t' at q
    induction q with
    | nil => contradiction
    | left b q _ =>
      cases he
      obtain ⟨z,hz,h⟩ := ih q
      exact ⟨_, by omega, .left a h⟩
    | right c q iq =>
      obtain ⟨z,hz,h⟩ := iq he
      exact ⟨_, by omega, .right c h⟩
    | pair b' c q _ =>
      cases he
      obtain ⟨z,hz,h⟩ := ih q
      have bound := triLetter a b c
      exact ⟨_, by omega, .pair a c h⟩

theorem EditScript.toPath {s t : List α} {k : ℕ} (p : EditScript s t k) :
    ∃ z ≤ k, AlignmentPath s t z := by
  induction p with
  | nil => exact ⟨0, le_rfl, .identity _⟩
  | snoc _ e ih =>
    obtain ⟨_, hz, h⟩ := ih
    obtain ⟨_, hy, h'⟩ := h.compose e.toPath
    exact ⟨_, by omega, h'⟩

theorem AlignmentPath.toScript {s t : List α} {k : ℕ} (p : AlignmentPath s t k) :
    EditScript s t k := by
  induction p with
  | nil => exact .nil _
  | left a p ih => exact .snoc (ih.prefix a) (.delete a _)
  | right a p ih => exact .snoc ih (.insert a _)
  | pair a b p ih =>
    by_cases hab : a=b
    · subst b; simpa [letterCost] using ih.prefix a
    · simpa [letterCost,hab] using EditScript.snoc (ih.prefix a) (.replace hab _)

end ThreeRunGap
