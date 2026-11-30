import OMAStatements.S_mo_358282

/-! Counterexample: R = ZMod 4 + (ZMod 4)[X] as a trivial square-zero extension,
x = (2, 0), y = (2, 1). Every element of (x) and (y) in common has first coordinate 0, and
(0, 2 X^N) lies in both for every N, while finitely many generators only reach bounded degree,
so (x) and (y) meet in an ideal that is not finitely generated. -/

namespace MO358282Aux
open Polynomial TrivSqZeroExt

abbrev A := ZMod 4
abbrev Rg := TrivSqZeroExt A A[X]

noncomputable def x : Rg := inl 2
noncomputable def y : Rg := inl 2 + inr 1

lemma mul_inr (z : Rg) (m : A[X]) (h : z.fst = 2) : z * inr m = inr (2 • m) := by
  ext
  · simp [h]
  · simp [h]

/-- Elements of the intersection have zero first coordinate. -/
lemma fst_zero (z : Rg) (hx : z ∈ Ideal.span {x}) (hy : z ∈ Ideal.span {y}) : z.fst = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hy
  have h1 := congrArg (fun t : Rg => t.snd.coeff 0) hs
  have h2 := congrArg (fun t : Rg => t.fst) hs
  simp [x, y] at h1 h2 ⊢
  revert h1 h2
  generalize r.fst = a; generalize s.fst = b
  generalize r.snd.coeff 0 = c; generalize s.snd.coeff 0 = d
  decide +revert


lemma mem_both (m : A[X]) : inr (2 • m) ∈ (Ideal.span {x} ⊓ Ideal.span {y} : Ideal Rg) := by
  refine ⟨Ideal.mem_span_singleton'.2 ⟨inr m, ?_⟩, Ideal.mem_span_singleton'.2 ⟨inr m, ?_⟩⟩
  · rw [mul_comm]; exact mul_inr x m (by simp [x])
  · rw [mul_comm]; exact mul_inr y m (by simp [y])

lemma not_fg : ¬ (Ideal.span {x} ⊓ Ideal.span {y} : Ideal Rg).FG := by
  rintro ⟨G, hG⟩
  set D : ℕ := ∑ g ∈ G, (g.snd.natDegree + 1) with hD
  have key : ∀ z ∈ Submodule.span Rg (G : Set Rg),
      z.fst = 0 ∧ ∀ n, D ≤ n → z.snd.coeff n = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem g hg =>
      have hJ : g ∈ (Ideal.span {x} ⊓ Ideal.span {y} : Ideal Rg) := by
        rw [← hG]; exact Submodule.subset_span hg
      refine ⟨fst_zero g hJ.1 hJ.2, fun n hn => ?_⟩
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have : g.snd.natDegree + 1 ≤ D := by
        rw [hD]
        exact Finset.single_le_sum (f := fun g : Rg => g.snd.natDegree + 1)
          (fun _ _ => Nat.zero_le _) hg
      omega
    | zero => simp
    | add a b _ _ ha hb =>
      refine ⟨by simp [ha.1, hb.1], fun n hn => ?_⟩
      simp [ha.2 n hn, hb.2 n hn]
    | smul r a _ ha =>
      refine ⟨by simp [ha.1], fun n hn => ?_⟩
      simp [ha.1, ha.2 n hn]
  have hm := mem_both (X ^ D)
  rw [← hG] at hm
  have := (key _ hm).2 D le_rfl
  simp at this
  revert this
  decide

end MO358282Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358282.main) := by
  intro h
  apply MO358282Aux.not_fg
  apply h
  · intro hx
    have := congrArg TrivSqZeroExt.fst hx
    simp [MO358282Aux.x] at this
    revert this; decide
  · intro hy
    have := congrArg TrivSqZeroExt.fst hy
    simp [MO358282Aux.y] at this
    revert this; decide
