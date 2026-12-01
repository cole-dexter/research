/- Cole Dexter and GPT 6.2 Astra. Companion to Alfuraidan–Algarni–Echi,
   doi:10.1051/ita/2026020, §6. Rebuild with proofs/three-run-edit-gap/check.sh. -/
import Mathlib

/-! Unit-cost string alignments and the maximum Hamming--Levenshtein gap. -/

namespace ThreeRunGap

/-- Corresponding coordinates in an alignment, listed in increasing order. -/
structure Pairing (m n : ℕ) where
  length : ℕ
  src : Fin length ↪o Fin m
  dst : Fin length ↪o Fin n

abbrev Matching (n : ℕ) := Pairing n n

variable {m n : ℕ} {α : Type*} [DecidableEq α]

/-- Number of substitutions along the selected pairs. -/
def Pairing.subst (M : Pairing m n) (u : Fin m → α) (v : Fin n → α) : ℕ :=
  (Finset.univ.filter (fun i : Fin M.length => u (M.src i) ≠ v (M.dst i))).card

/-- Every unpaired input is deleted and every unpaired output inserted. -/
def Pairing.cost (M : Pairing m n) (u : Fin m → α) (v : Fin n → α) : ℕ :=
  (m - M.length) + (n - M.length) + M.subst u v

/-- In an equal-length alignment there are equally many insertions and deletions. -/
def Matching.skips (M : Matching n) : ℕ := n - M.length

/-- Number of selected input coordinates aligned against a different letter
of the same word. -/
def Matching.cross (M : Matching n) (u : Fin n → α) : ℕ := M.subst u u

/-- Substitution-only distance. -/
def hamming (u v : Fin n → α) : ℕ :=
  (Finset.univ.filter (fun i => u i ≠ v i)).card

/-- Unit-cost Levenshtein distance in its global alignment form. -/
noncomputable def lev (u : Fin m → α) (v : Fin n → α) : ℕ :=
  sInf {k | ∃ M : Pairing m n, M.cost u v = k}

def Pairing.empty (m n : ℕ) : Pairing m n where
  length := 0
  src := OrderEmbedding.ofStrictMono Fin.elim0 (fun i => Fin.elim0 i)
  dst := OrderEmbedding.ofStrictMono Fin.elim0 (fun i => Fin.elim0 i)

theorem exists_optimal (u : Fin m → α) (v : Fin n → α) :
    ∃ M : Pairing m n, M.cost u v = lev u v := by
  exact Nat.sInf_mem (s := {k | ∃ M : Pairing m n, M.cost u v = k})
    ⟨_, Pairing.empty m n, rfl⟩

theorem lev_le_cost (M : Pairing m n) (u : Fin m → α) (v : Fin n → α) :
    lev u v ≤ M.cost u v := Nat.sInf_le ⟨M, rfl⟩

private def pairedTargets (M : Matching n) : Finset (Fin n) :=
  Finset.univ.map M.dst.toEmbedding

private def unpairedTargets (M : Matching n) : Finset (Fin n) :=
  Finset.univ \ pairedTargets M

private theorem unpaired_card (M : Matching n) : (unpairedTargets M).card = M.skips := by
  simp [unpairedTargets, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    pairedTargets, Matching.skips]

private theorem hamming_split (M : Matching n) (u v : Fin n → α) :
    hamming u v =
      (Finset.univ.filter (fun i : Fin M.length => u (M.dst i) ≠ v (M.dst i))).card +
      ((unpairedTargets M).filter (fun i => u i ≠ v i)).card := by
  let p := fun i : Fin n => u i ≠ v i
  have hun : pairedTargets M ∪ unpairedTargets M = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hdis : Disjoint ((pairedTargets M).filter p) ((unpairedTargets M).filter p) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2 (Finset.mem_filter.mp hi).1
  change (Finset.univ.filter p).card = _
  rw [← hun, Finset.filter_union, Finset.card_union_of_disjoint hdis]
  simp [pairedTargets, Finset.filter_map, p]

/-- Each edit alignment pays for all Hamming mismatches except those gained
by matching a coordinate to a different letter in the source word. -/
theorem hamming_le_cost_cross (M : Matching n) (u v : Fin n → α) :
    hamming u v + M.skips ≤ M.cost u v + M.cross u := by
  let f := fun i : Fin M.length => u (M.dst i) ≠ v (M.dst i)
  let p := fun i : Fin M.length => u (M.src i) ≠ v (M.dst i)
  let q := fun i : Fin M.length => u (M.src i) ≠ u (M.dst i)
  have hsub : Finset.univ.filter f ⊆ Finset.univ.filter p ∪ Finset.univ.filter q := by
    intro i hi
    have hf := (Finset.mem_filter.mp hi).2
    by_cases h : u (M.src i) = u (M.dst i)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [p, h, f] using hf⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hsum : (Finset.univ.filter f).card ≤ M.subst u v + M.cross u :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hu := (Finset.card_filter_le (unpairedTargets M) (fun i => u i ≠ v i)).trans_eq
    (unpaired_card M)
  have hsplit : hamming u v = (Finset.univ.filter f).card +
      ((unpairedTargets M).filter fun i => u i ≠ v i).card := hamming_split M u v
  change hamming u v + M.skips ≤ M.skips + M.skips + M.subst u v + M.cross u
  omega

/-- Given an alignment, select a target that matches all its paired letters
and differs from the input at every unpaired destination. -/
theorem alignment_witness [Nontrivial α] (M : Matching n) (u : Fin n → α) :
    ∃ v : Fin n → α, hamming u v = M.cross u + M.skips ∧ M.cost u v = 2 * M.skips := by
  classical
  let v : Fin n → α := fun j =>
    if h : ∃ i : Fin M.length, M.dst i = j then u (M.src h.choose)
    else (exists_ne (u j)).choose
  have hv (i : Fin M.length) : v (M.dst i) = u (M.src i) := by
    have h : ∃ k, M.dst k = M.dst i := ⟨i, rfl⟩
    simp only [v, dif_pos h, M.dst.injective h.choose_spec]
  have hrest : (unpairedTargets M).filter (fun j => u j ≠ v j) = unpairedTargets M := by
    apply Finset.filter_eq_self.mpr
    intro j hj
    have hx : ¬∃ i, M.dst i = j := by
      intro ⟨i, hi⟩
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
    simpa [v, hx] using (exists_ne (u j)).choose_spec.symm
  refine ⟨v, ?_, ?_⟩
  · rw [hamming_split M, hrest, unpaired_card]
    congr 1
    simp [Matching.cross, Pairing.subst, hv, ne_comm]
  · simp [Pairing.cost, Pairing.subst, hv, Matching.skips, Nat.two_mul]

/-- Maximum discrepancy over all target words of the same length. -/
noncomputable def hl (u : Fin n → α) : ℕ :=
  sSup {x | ∃ v : Fin n → α, hamming u v - lev u v = x}

/-- Score of the best order-preserving self-alignment. -/
noncomputable def alignmentGap (u : Fin n → α) : ℕ :=
  sSup {x | ∃ M : Matching n, M.cross u - M.skips = x}

private theorem hl_bdd (u : Fin n → α) :
    BddAbove {x | ∃ v : Fin n → α, hamming u v - lev u v = x} := by
  refine ⟨n, ?_⟩
  rintro x ⟨v, rfl⟩
  apply (Nat.sub_le _ _).trans
  simpa [hamming] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => u i ≠ v i)

private theorem alignment_bdd (u : Fin n → α) :
    BddAbove {x | ∃ M : Matching n, M.cross u - M.skips = x} := by
  refine ⟨n, ?_⟩
  rintro x ⟨M, rfl⟩
  have hc : M.cross u ≤ M.length := by
    simpa [Matching.cross, Pairing.subst] using Finset.card_filter_le
      (Finset.univ : Finset (Fin M.length)) (fun i => u (M.src i) ≠ u (M.dst i))
  exact (Nat.sub_le _ _).trans <| hc.trans <| by simpa using Fintype.card_le_of_injective _ M.src.injective

theorem gap_le_hl (u v : Fin n → α) : hamming u v - lev u v ≤ hl u :=
  le_csSup (hl_bdd u) ⟨v, rfl⟩

theorem score_le_alignmentGap (M : Matching n) (u : Fin n → α) :
    M.cross u - M.skips ≤ alignmentGap u := le_csSup (alignment_bdd u) ⟨M, rfl⟩

/-- The maximum Hamming--Levenshtein gap of any word is exactly its optimal
self-alignment score. Both maxima are attained, even for an infinite alphabet. -/
theorem hl_eq_alignmentGap [Nontrivial α] (u : Fin n → α) : hl u = alignmentGap u := by
  apply le_antisymm
  · apply csSup_le (s := {x | ∃ v : Fin n → α, hamming u v - lev u v = x}) ⟨_, u, rfl⟩
    rintro x ⟨v, rfl⟩
    obtain ⟨M, hM⟩ := exists_optimal u v
    have h := hamming_le_cost_cross M u v
    have hs := score_le_alignmentGap M u
    omega
  · apply csSup_le (s := {x | ∃ M : Matching n, M.cross u - M.skips = x})
      ⟨_, Pairing.empty n n, rfl⟩
    rintro x ⟨M, rfl⟩
    obtain ⟨v, hv, hcost⟩ := alignment_witness M u
    have h := lev_le_cost M u v
    have hs := gap_le_hl u v
    omega

theorem exists_best_alignment (u : Fin n → α) :
    ∃ M : Matching n, M.cross u - M.skips = alignmentGap u :=
  Nat.sSup_mem (s := {x | ∃ M : Matching n, M.cross u - M.skips = x})
    ⟨_, Pairing.empty n n, rfl⟩ (alignment_bdd u)

theorem exists_worst_target (u : Fin n → α) :
    ∃ v : Fin n → α, hamming u v - lev u v = hl u :=
  Nat.sSup_mem (s := {x | ∃ v : Fin n → α, hamming u v - lev u v = x})
    ⟨_, u, rfl⟩ (hl_bdd u)

/-- Weights 1 for equal letters, 2 for unequal letters. Maximizing their sum
over increasing matchings is the weighted longest common subsequence problem. -/
noncomputable def weightedMaximum (u : Fin n → α) : ℕ :=
  sSup {x | ∃ M : Matching n, M.length + M.cross u = x}

def Pairing.identity (n : ℕ) : Matching n where
  length := n
  src := .refl _
  dst := .refl _

private theorem Pairing.length_le_dst (M : Pairing m n) : M.length ≤ n := by
  simpa using Fintype.card_le_of_injective M.dst M.dst.injective

private theorem bounded_weight (u : Fin n → α) :
    BddAbove {x | ∃ M : Matching n, M.length + M.cross u = x} := by
  refine ⟨2*n, ?_⟩
  rintro x ⟨M, rfl⟩
  have hlen := M.length_le_dst
  have hcross : M.cross u ≤ M.length := by
    simpa [Matching.cross, Pairing.subst] using Finset.card_filter_le
      (Finset.univ : Finset (Fin M.length)) (fun i => u (M.src i) ≠ u (M.dst i))
  omega

/-- Exact combinatorial optimization objective for a single input word. -/
theorem weightedMaximum_eq [Nontrivial α] (u : Fin n → α) :
    weightedMaximum u = n + hl u := by
  rw [hl_eq_alignmentGap]
  have hle (M : Matching n) : M.length + M.cross u ≤ weightedMaximum u :=
    le_csSup (bounded_weight u) ⟨M, rfl⟩
  apply le_antisymm
  · apply csSup_le (s := {x | ∃ M : Matching n, M.length + M.cross u = x})
      ⟨_, Pairing.empty n n, rfl⟩
    rintro k ⟨M, rfl⟩
    have best := score_le_alignmentGap M u
    have len := M.length_le_dst
    change M.cross u - (n-M.length) ≤ alignmentGap u at best
    omega
  · have hi := hle (Pairing.identity n)
    have hbase : n ≤ weightedMaximum u := by
      change n + _ ≤ weightedMaximum u at hi
      omega
    obtain ⟨M, best⟩ := exists_best_alignment u
    have h := hle M
    have len := M.length_le_dst
    change M.cross u - (n-M.length) = alignmentGap u at best
    omega

#print axioms hl_eq_alignmentGap
#print axioms weightedMaximum_eq

end ThreeRunGap
