import Mathlib

/-!
# Blossoms and Colorings

Source: https://mathoverflow.net/questions/227370 (Manfred Weis)
Credit: @cole-dexter and GPT-6 via Codex

Worst-case approximation of the proposed recursive coloring heuristic.
The question leaves matching selection and tie breaking unspecified. We allow
a fresh matching at each removal and take the worst over legal root choices.
There is no probability distribution or fixed matching policy in this model.
Vertices have natural number labels and each round uses the induced graph
on the labels still present. This addresses the approximation question,
not the request for literature.
-/

namespace OMA.S_mo_227370

/-- Proper coloring of the induced graph with at most k colors. -/
def Col (G : SimpleGraph ℕ) (S : Finset ℕ) (k : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ x ∈ S, f x < k) ∧
    ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y

def Opt (G : SimpleGraph ℕ) (S : Finset ℕ) (k : ℕ) : Prop :=
  Col G S k ∧ ∀ j, Col G S j → k ≤ j

/-- A simple odd cycle based at v. Pairing consecutive vertices after v
matches all but the root, making this an alternating blossom. -/
def Root (G : SimpleGraph ℕ) (S : Finset ℕ) (v : ℕ) : Prop :=
  ∃ (u w : ℕ) (l : List ℕ), Even l.length ∧
    (v :: u :: (l ++ [w])).Nodup ∧
    (∀ x ∈ (v :: u :: (l ++ [w])), x ∈ S) ∧
    ((v :: u :: (l ++ [w])) ++ [v]).IsChain G.Adj

/-- Delete roots one at a time, always witnessing the blossom in the
current induced graph. The stopping condition is imposed by Run.round. -/
inductive Peel (G : SimpleGraph ℕ) : Finset ℕ → Finset ℕ → Prop
  | stop (S) : Peel G S S
  | step {S T : Finset ℕ} {v : ℕ} :
      v ∈ S → Root G S v → Peel G (S.erase v) T → Peel G S T

/-- Bicolor the remainder, counting only colors used, then use fresh
colors on the removed roots. -/
inductive Run (G : SimpleGraph ℕ) : Finset ℕ → ℕ → Prop
  | nil : Run G ∅ 0
  | round {S T : Finset ℕ} {k c : ℕ} :
      T.Nonempty → T ⊆ S → Peel G S T → Opt G T k → k ≤ 2 →
      Run G (S \ T) c → Run G S (k + c)

/-- Every finite graph admits a run, and all runs give proper colorings.
On n vertices, n ≥ 3, the exact worst-case approximation factor is n/3.
Each extremal graph also admits an optimal execution. -/
theorem main :
    (∀ (G : SimpleGraph ℕ) (S : Finset ℕ), ∃ c, Run G S c) ∧
    (∀ (G : SimpleGraph ℕ) (S : Finset ℕ) (c : ℕ), Run G S c → Col G S c) ∧
    (∀ (G : SimpleGraph ℕ) (S : Finset ℕ) (c k : ℕ),
      3 ≤ S.card → Run G S c → Opt G S k → 3 * c ≤ S.card * k) ∧
    ∀ n : ℕ, 3 ≤ n → ∃ (G : SimpleGraph ℕ) (S : Finset ℕ),
      S.card = n ∧ Opt G S 3 ∧ Run G S n ∧ Run G S 3 := by
  sorry

end OMA.S_mo_227370
