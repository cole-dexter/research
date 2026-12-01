/- Cole Dexter and GPT 6.2 Astra. Companion to Alfuraidan–Algarni–Echi,
   doi:10.1051/ita/2026020, §6. Rebuild with proofs/three-run-edit-gap/check.sh. -/
import Alignment
import EditPaths

namespace ThreeRunGap

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
private theorem selected_sublist {s : List α} {r : ℕ} (f : Fin r ↪o Fin s.length) :
    (List.ofFn (fun i => s.get (f i))).Sublist s := by
  have h := List.map_getElem_sublist (l := s) (is := List.ofFn f)
    (List.pairwise_ofFn.mpr f.strictMono)
  simpa [List.map_ofFn, Function.comp_def] using h

private theorem path_from_selection {s t : List α} (h : s.Sublist t) :
    AlignmentPath t s (t.length-s.length) := by
  induction h with
  | slnil => exact .nil
  | cons a h ih =>
    have len := h.length_le
    convert AlignmentPath.left a ih using 1
    simp
    omega
  | cons_cons a _ ih =>
    simpa [letterCost] using AlignmentPath.pair a a ih

private theorem AlignmentPath.swap {s t : List α} {c : ℕ} (h : AlignmentPath s t c) :
    AlignmentPath t s c := by
  induction h with
  | nil => exact .nil
  | left a _ ih => exact .right a ih
  | right b _ ih => exact .left b ih
  | pair a b _ ih => simpa [letterCost, eq_comm] using AlignmentPath.pair b a ih

private theorem path_pointwise {n : ℕ} (f g : Fin n → α) :
    AlignmentPath (List.ofFn f) (List.ofFn g) (∑ i, letterCost (f i) (g i)) := by
  induction n with
  | zero => simp; exact .nil
  | succ n ih =>
    simpa [List.ofFn_succ, Fin.sum_univ_succ, Nat.add_comm] using
      AlignmentPath.pair (f 0) (g 0) (ih (fun i => f i.succ) (fun i => g i.succ))

private theorem subst_sum {m n} (M : Pairing m n) (f : Fin m → α) (g : Fin n → α) :
    M.subst f g = ∑ i, letterCost (f (M.src i)) (g (M.dst i)) := by
  simp [Pairing.subst, letterCost, Finset.card_filter]

omit [DecidableEq α] in
private theorem EditScript.append {s t u : List α} {k l : ℕ} (p : EditScript s t k)
    (q : EditScript t u l) : EditScript s u (k+l) := by
  induction q with
  | nil => exact p
  | snoc _ e ih => exact .snoc ih e

/-- Delete the unpaired source positions, substitute along the chosen pairs, then
    insert the unpaired target positions. Every alignment therefore gives a script
    of exactly its own cost. -/
theorem Pairing.toScript {s t : List α} (M : Pairing s.length t.length) :
    EditScript s t (M.cost s.get t.get) := by
  have leftPath := path_from_selection (selected_sublist M.src)
  have rightPath := (path_from_selection (selected_sublist M.dst)).swap
  have paired := path_pointwise (fun i => s.get (M.src i)) (fun i => t.get (M.dst i))
  have script := (leftPath.toScript.append paired.toScript).append rightPath.toScript
  simpa [Pairing.cost, subst_sum, Nat.add_right_comm] using script

private def prependIndex {k n : ℕ} (f : Fin k ↪o Fin n) : Fin (k+1) ↪o Fin (n+1) :=
  OrderEmbedding.ofStrictMono (Fin.cons 0 (fun i => (f i).succ))
    (Fin.strictMono_cons.mpr ⟨fun _ => Fin.succ_pos _, Fin.strictMono_succ.comp f.strictMono⟩)

private theorem selected_len {k n : ℕ} (f : Fin k ↪o Fin n) : k ≤ n := by
  simpa using Fintype.card_le_of_injective f f.injective

/-- Recover the increasing index pairing of a column alignment by numbering its
    source and target letters from the left. -/
private theorem AlignmentPath.toPairing {s t : List α} {k : ℕ} (p : AlignmentPath s t k) :
    ∃ M : Pairing s.length t.length, M.cost s.get t.get = k := by
  induction p with
  | nil => exact ⟨Pairing.empty 0 0, by simp [Pairing.cost, subst_sum, Pairing.empty]⟩
  | @left s t k a _ ih =>
    obtain ⟨M,hM⟩ := ih
    let R : Pairing (a::s).length t.length :=
      ⟨M.length, M.src.trans (Fin.succOrderEmb _), M.dst⟩
    refine ⟨R, ?_⟩
    have len := selected_len M.src
    simp [R,Pairing.cost,subst_sum] at hM ⊢
    omega
  | @right s t k b _ ih =>
    obtain ⟨M,hM⟩ := ih
    let R : Pairing s.length (b::t).length :=
      ⟨M.length, M.src, M.dst.trans (Fin.succOrderEmb _)⟩
    refine ⟨R, ?_⟩
    have len := selected_len M.dst
    simp [R,Pairing.cost,subst_sum] at hM ⊢
    omega
  | @pair s t k a b _ ih =>
    obtain ⟨M,hM⟩ := ih
    let R : Pairing (a::s).length (b::t).length :=
      ⟨M.length+1, prependIndex M.src, prependIndex M.dst⟩
    refine ⟨R, ?_⟩
    simp [R,Pairing.cost,subst_sum,Fin.sum_univ_succ,prependIndex] at hM ⊢
    omega

/-- Every ordinary edit script costs at least the alignment minimum. -/
theorem lev_le_script {s t : List α} {k : ℕ} (p : EditScript s t k) :
    lev s.get t.get ≤ k := by
  obtain ⟨j,hj,h⟩ := p.toPath
  obtain ⟨M,hM⟩ := h.toPairing
  exact (lev_le_cost M s.get t.get).trans (hM ▸ hj)

/-- An ordinary edit script attains the alignment minimum. -/
theorem exists_script_lev (s t : List α) : EditScript s t (lev s.get t.get) := by
  obtain ⟨M,hM⟩ := exists_optimal s.get t.get
  rw [← hM]
  exact M.toScript

/-- The alignment definition is precisely the minimum number of unrestricted
    single-character insertions, deletions and substitutions. -/
theorem lev_isLeast_script (s t : List α) :
    IsLeast {k | EditScript s t k} (lev s.get t.get) :=
  ⟨exists_script_lev s t, fun _ => lev_le_script⟩

private theorem lev_reindex {m n m' n' : ℕ} (u : Fin m → α) (v : Fin n → α)
    (u' : Fin m' → α) (v' : Fin n' → α) (hm : m=m') (hn : n=n')
    (hu : ∀ i, u i = u' (i.cast hm)) (hv : ∀ i, v i = v' (i.cast hn)) :
    lev u v = lev u' v' := by
  subst m'
  subst n'
  have eu : u = u' := funext hu
  have ev : v = v' := funext hv
  rw [eu,ev]

/-- With the same indexed input words used by the maximal-gap theorem, the
    minimum unit-cost edit script has length exactly `lev u v`. -/
theorem lev_isLeast_script_ofFn {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    IsLeast {k | EditScript (List.ofFn u) (List.ofFn v) k} (lev u v) := by
  rw [lev_reindex u v (List.ofFn u).get (List.ofFn v).get
    (List.length_ofFn.symm) (List.length_ofFn.symm) (by simp) (by simp)]
  exact lev_isLeast_script _ _

#print axioms lev_isLeast_script_ofFn

end ThreeRunGap
