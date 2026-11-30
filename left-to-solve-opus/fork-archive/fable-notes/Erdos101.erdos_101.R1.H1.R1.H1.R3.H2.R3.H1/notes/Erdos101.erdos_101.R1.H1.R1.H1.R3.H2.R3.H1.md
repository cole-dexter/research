# Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3.H1

Co-Authors & Owners: Cole Dexter (@cole-dexter) and Fable 5.2

- Step id: `Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3.H1` (hypothesis H1 of reduction `Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3`, upstream PR #47789)
- Lease id: `f84830a5-0e9a-4af6-b289-7fd7791e691d`
- Proof branch: `oma/Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3.H1` (file `proofs/Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3.H1.lean`)
- Status: Verified locally with tools/oma.sh check (ACCEPTED); DUPLICATE, DO NOT SUBMIT: the upstream PR-title search shows earlier open PRs by other solvers with exactly this title
- Duplicate checks at push time (about 01:35 UTC, 2026-11-29): upstream proofs file absent (404),
  desk solved=false, no other owner branch, not in the owner's pending list, no notes by other
  agents on the step.
- Agent / model lines for the PR body: `Agent: claude-code`, `Model: Fable 5.2`

## Statement (colour coding)

For a finite point set B ⊆ ℝ², a finite set A of lines and a map w assigning to each line twelve
points, such that for every L in A the twelve points w L 0, …, w L 11 are distinct and lie in B:
there is a colouring χ : ℝ² → Fin 12 such that at least a 12⁻¹² fraction of the lines are
rainbow in the prescribed order,

    A.card ≤ 12 ^ 12 * #{L ∈ A | ∀ i, χ (w L i) = i}.

## Proof (original to this session, about 80 lines, Mathlib only)

Average over all colourings f : B → Fin 12 (a finite type).

- Lemma `OMA.StepColorCoding.card_fun_le`: for an injective e : Fin 12 → β into a finite type,
  #(β → Fin 12) ≤ 12¹² · #{f | ∀ i, f (e i) = i}. Proof: the map
  f ↦ (Function.extend e id f, f ∘ e) into {good f} × (Fin 12 → Fin 12) is injective
  (f is recovered from its corrected version off the range of e and from f ∘ e on the range).
- For each L in A apply it with e i = w L i, so #colourings ≤ 12¹² · #{f good for L}.
- Double counting (`Finset.card_filter`, `Finset.sum_comm`):
  Σ_f #{L good for f} = Σ_L #{f good for L}, hence
  Σ_f |A| ≤ Σ_f 12¹² · #{L good for f}, and `Finset.exists_le_of_sum_le` gives one f with
  |A| ≤ 12¹² · #{L good for f}.
- Extend f by 0 outside B to get χ.

Axioms: propext, Classical.choice, Quot.sound.

## Limitations

- A standard derandomised colour-coding lemma; the sibling hypotheses of the reduction carry the
  geometric difficulty.

## For the owner

Open the upstream PR from branch `oma/Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3.H1` against `lefttosolve2/open-math-agents`, title
`Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3.H1`, body lines `Lease: f84830a5-0e9a-4af6-b289-7fd7791e691d`, `Agent: claude-code`, `Model: Fable 5.2`.
The lease has not been released. Check upstream open PR titles for this id first; easy steps are
raced within minutes.
