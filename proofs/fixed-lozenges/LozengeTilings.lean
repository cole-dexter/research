import LozengeBoard
import LozengeSeries

/-! Tilings by unit triangles and lozenges as partitions of the actual board.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace Lozenge
open Finset LozengeMatching

/-- The set of lozenges that cover a specified elementary triangle. -/
def incident (M : Finset (ℕ×ℕ)) (v : ℕ) := M.filter fun e => e.1=v ∨ e.2=v

/-- A tiling chooses its single-triangle tiles and its two-triangle lozenges.
Both sorts of tiles lie on the board and each board triangle is covered once. -/
@[ext] structure Tiling (n k : ℕ) where
  singles : Finset ℕ
  lozenges : Finset (ℕ×ℕ)
  singles_on_board : ∀ v∈singles, BoardVertex n v
  lozenges_on_board : lozenges ⊆ boardEdges n
  covers_once : ∀ v, BoardVertex n v →
    (if v∈singles then 1 else 0) + (incident lozenges v).card = 1
  size : lozenges.card = k

private noncomputable def cells (n : ℕ) : Finset ℕ := by
  classical exact (range (2*(n*n+n+1))).filter (BoardVertex n)

private theorem in_cells {n v : ℕ} : v∈cells n ↔ BoardVertex n v := by
  classical
  rw [cells,mem_filter,mem_range]
  apply and_iff_right_of_imp
  intro h
  rcases h with ⟨x,y,h,rfl⟩|⟨x,y,h,rfl⟩
  all_goals
    have p := Nat.mul_le_mul_left n (show x ≤ n by omega)
    simp only [downCode,upCode]
    omega

private theorem endpoint_vertices {n d u : ℕ} (he : (d,u)∈boardEdges n) :
    BoardVertex n d ∧ BoardVertex n u := by
  obtain ⟨hd,hu⟩ := mem_boardEdges.mp he
  have start := down_start hd
  obtain ⟨valid,_⟩ := next_ok start (mem_next.mpr ⟨hu,by simp⟩)
  exact ⟨start.1,valid⟩

private theorem matching_of_coverage {n k : ℕ} (T : Tiling n k) : IsMatching T.lozenges := by
  have unique (v) (hv : BoardVertex n v) : (incident T.lozenges v).card ≤ 1 := by
    have := T.covers_once v hv
    omega
  constructor
  · intro e he f hf eq
    have hv := (endpoint_vertices (T.lozenges_on_board he)).1
    exact card_le_one.mp (unique e.1 hv) e (mem_filter.mpr ⟨he,Or.inl rfl⟩)
      f (mem_filter.mpr ⟨hf,Or.inl eq.symm⟩)
  · intro e he f hf eq
    have hv := (endpoint_vertices (T.lozenges_on_board he)).2
    exact card_le_one.mp (unique e.2 hv) e (mem_filter.mpr ⟨he,Or.inr rfl⟩)
      f (mem_filter.mpr ⟨hf,Or.inr eq.symm⟩)

private theorem incident_le_one {n : ℕ} {M : Finset (ℕ×ℕ)} (onBoard : M ⊆ boardEdges n)
    (matching : IsMatching M) (v : ℕ) : (incident M v).card ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨he,pe⟩ := mem_filter.mp he
  obtain ⟨hf,pf⟩ := mem_filter.mp hf
  obtain ⟨de,ue⟩ := board_edge_parity (onBoard he)
  obtain ⟨df,uf⟩ := board_edge_parity (onBoard hf)
  rcases pe with h|h <;> rcases pf with j|j
  · exact matching.1 he hf (h.trans j.symm)
  · omega
  · omega
  · exact matching.2 he hf (h.trans j.symm)

private noncomputable def leftovers (n : ℕ) (M : Finset (ℕ×ℕ)) : Finset ℕ :=
  (cells n).filter fun v => incident M v = ∅

private theorem leftovers_eq {n k : ℕ} (T : Tiling n k) : leftovers n T.lozenges = T.singles := by
  ext v
  simp only [leftovers,mem_filter,in_cells]
  constructor
  · rintro ⟨hv,h0⟩
    have cover := T.covers_once v hv
    by_contra h
    simp [h,h0] at cover
  · intro hm
    have hv := T.singles_on_board v hm
    refine ⟨hv,card_eq_zero.mp ?_⟩
    have h := T.covers_once v hv
    simp [hm] at h
    exact card_eq_zero.mpr h

private abbrev FixedMatching (n k : ℕ) :=
  ↥((matchings (boardEdges n)).filter fun M => M.card=k)

private noncomputable def fill {n k : ℕ} (M : FixedMatching n k) : Tiling n k where
  singles := leftovers n M.val
  lozenges := M.val
  singles_on_board := fun _ h => in_cells.mp (mem_filter.mp h).1
  lozenges_on_board := (mem_matchings.mp (mem_filter.mp M.property).1).1
  covers_once v hv := by
    have h := mem_matchings.mp (mem_filter.mp M.property).1
    have small := incident_le_one h.1 h.2 v
    by_cases no : incident M.val v = ∅
    · simp [leftovers,in_cells.mpr hv,no]
    · have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr no)
      simp [leftovers,no]
      omega
  size := (mem_filter.mp M.property).2

/-- Discarding the singleton tiles and filling all uncovered triangles are
inverse operations. -/
noncomputable def tilingEquiv (n k : ℕ) : Tiling n k ≃ FixedMatching n k where
  toFun T := ⟨T.lozenges,mem_filter.mpr ⟨mem_matchings.mpr ⟨T.lozenges_on_board,
    matching_of_coverage T⟩,T.size⟩⟩
  invFun := fill
  left_inv T := Tiling.ext (leftovers_eq T) rfl
  right_inv _ := rfl

/-- The literal partition count agrees with the matching count for every board and every k. -/
theorem tiling_count (n k : ℕ) :
    Nat.card (Tiling n k) = matchCount (boardEdges n) k := by
  classical
  rw [Nat.card_congr (tilingEquiv n k),Nat.card_eq_fintype_card]
  exact Fintype.card_coe _

#print axioms tiling_count
end Lozenge
