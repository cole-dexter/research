/-
  Basic.lean — Rooted binary phylogenetic trees, Ordered Leaf Attachment (OLA)
  encoding, Prefix-Annotation Commutation, and Clade-Splitter Subtree Locality.

  Co-authors and owners: Cole Dexter and Gemini 4 Neon.
-/

namespace OLA

/-- A leaf-labeled rooted binary tree with natural-number leaf labels. -/
inductive BTree where
  | leaf : Nat → BTree
  | node : BTree → BTree → BTree
  deriving DecidableEq, Repr

/-- Left-to-right list of leaf labels of a rooted binary tree. -/
def BTree.leaves : BTree → List Nat
  | .leaf x => [x]
  | .node l r => l.leaves ++ r.leaves

/-- Number of leaves of a rooted binary tree. -/
def BTree.leafCount : BTree → Nat
  | .leaf _ => 1
  | .node l r => l.leafCount + r.leafCount

/-- Height (maximum leaf depth in edges) of a rooted binary tree. -/
def BTree.ht : BTree → Nat
  | .leaf _ => 0
  | .node l r => 1 + max l.ht r.ht

/-- Clade-founder: minimum leaf label in a rooted binary tree. -/
def BTree.cf : BTree → Nat
  | .leaf x => x
  | .node l r => min l.cf r.cf

/-- Clade-splitter at the root of a binary tree (`0` on a single leaf). -/
def BTree.cs : BTree → Nat
  | .leaf _ => 0
  | .node l r => max l.cf r.cf

/-- List of all internal clade-splitters of a binary tree (length `leafCount - 1`). -/
def BTree.splitters : BTree → List Nat
  | .leaf _ => []
  | .node l r => max l.cf r.cf :: (l.splitters ++ r.splitters)

/-- Relabel all leaves of a binary tree by `f : Nat → Nat`. -/
def BTree.relabel (f : Nat → Nat) : BTree → BTree
  | .leaf x => .leaf (f x)
  | .node l r => .node (l.relabel f) (r.relabel f)

/-- Restriction of an unlabeled binary tree to leaves satisfying `p`,
    suppressing degree-two internal vertices. -/
def BTree.restrict (p : Nat → Bool) : BTree → Option BTree
  | .leaf x => if p x then some (.leaf x) else none
  | .node l r =>
    match l.restrict p, r.restrict p with
    | some l', some r' => some (.node l' r')
    | some l', none => some l'
    | none, some r' => some r'
    | none, none => none

/-- Subtree relation on `BTree`. -/
inductive SubtreeOf (S : BTree) : BTree → Prop where
  | refl : SubtreeOf S S
  | left {l r : BTree} : SubtreeOf S l → SubtreeOf S (.node l r)
  | right {l r : BTree} : SubtreeOf S r → SubtreeOf S (.node l r)

/-- Pairwise distinct elements in a list (`Nodup`). -/
inductive Nodup {α : Type} : List α → Prop where
  | nil : Nodup []
  | cons {x : α} {xs : List α} : x ∉ xs → Nodup xs → Nodup (x :: xs)

/-- Vertex-annotated binary tree used by the operational top-down OLA encoder
    of Richman, Zhang, and Matsen IV (2026). -/
inductive LTNode where
  | lleaf : Nat → LTNode
  | lnode : Int → LTNode → LTNode → LTNode
  deriving DecidableEq, Repr

/-- Label at the root of an `LTNode`. -/
def LTNode.label : LTNode → Int
  | .lleaf x => Int.ofNat x
  | .lnode lbl _ _ => lbl

/-- Leaf list of an `LTNode`. -/
def LTNode.leaves : LTNode → List Nat
  | .lleaf x => [x]
  | .lnode _ l r => l.leaves ++ r.leaves

/-- Canonical OLA vertex annotation: leaves carry `+x` and internal vertices carry
    `-max(cf(left), cf(right))`. -/
def BTree.annotate : BTree → LTNode
  | .leaf x => .lleaf x
  | .node l r => .lnode (-(Int.ofNat (max l.cf r.cf))) l.annotate r.annotate

/-- Filter an `LTNode` to leaves satisfying `p`, suppressing unary internal nodes
    while preserving the original full-tree integer labels on surviving binary nodes. -/
def LTNode.filter (p : Nat → Bool) : LTNode → Option LTNode
  | .lleaf x => if p x then some (.lleaf x) else none
  | .lnode lbl l r =>
    match l.filter p, r.filter p with
    | some l', some r' => some (.lnode lbl l' r')
    | some l', none => some l'
    | none, some r' => some r'
    | none, none => none

/-- Query the label of the sibling of leaf `target` in an `LTNode`. -/
def LTNode.siblingLabel (target : Nat) : LTNode → Option Int
  | .lleaf _ => none
  | .lnode _ l r =>
    if l == .lleaf target then some r.label
    else if r == .lleaf target then some l.label
    else
      match l.siblingLabel target with
      | some v => some v
      | none => r.siblingLabel target

/-- Operational top-down OLA pruning step: records the sibling label of leaf `target`
    and deletes leaf `target` (suppressing its parent). -/
def olaPruneStep (target : Nat) (lt : LTNode) : Int × Option LTNode :=
  let val := (lt.siblingLabel target).getD 0
  let next := lt.filter (fun x => x != target)
  (val, next)

/-- Auxiliary top-down loop pruning ranks `k, k-1, ..., 1` and writing entries in
    index order `1, 2, ..., k`. -/
def olaTopDownAux : Nat → Option LTNode → List Int → List Int
  | 0, _, acc => acc
  | k + 1, none, acc => olaTopDownAux k none (0 :: acc)
  | k + 1, some lt, acc =>
    let (v, next) := olaPruneStep (k + 1) lt
    olaTopDownAux k next (v :: acc)

/-- Operational top-down OLA encoding vector `(a_1(T), ..., a_{n-1}(T))` of length `n - 1`. -/
def olaEncode (T : BTree) (n : Nat) : List Int :=
  olaTopDownAux (n - 1) (some T.annotate) []

/-- Direct OLA entry `a_m(T)` at rank `m` via prefix restriction `T|_{≤ m}`. -/
def olaEntry (T : BTree) (m : Nat) : Int :=
  match T.restrict (fun x => decide (x ≤ m)) with
  | none => 0
  | some tm => (tm.annotate.siblingLabel m).getD 0

/-- Direct OLA vector `(olaEntry T 1, ..., olaEntry T (n-1))`. -/
def olaVector (T : BTree) (n : Nat) : List Int :=
  (List.range (n - 1)).map (fun i => olaEntry T (i + 1))

/-- Hamming distance between two integer lists. -/
def hammingDist : List Int → List Int → Nat
  | [], [] => 0
  | x :: xs, y :: ys => (if x == y then 0 else 1) + hammingDist xs ys
  | xs, [] => xs.length
  | [], ys => ys.length

/-- OLA distance `d_OLA(T, T')` on `{0, ..., n-1}`. -/
def olaDist (T T' : BTree) (n : Nat) : Nat :=
  hammingDist (olaVector T n) (olaVector T' n)

/-- Count of strictly negative entries in an OLA vector. -/
def negEntryCount : List Int → Nat
  | [] => 0
  | x :: xs => (if x < 0 then 1 else 0) + negEntryCount xs

/-! ### Nodup helper lemmas -/

theorem nodup_append_left {α : Type} {l1 l2 : List α} (h : Nodup (l1 ++ l2)) : Nodup l1 := by
  induction l1 with
  | nil => exact Nodup.nil
  | cons x xs ih =>
    cases h with
    | cons hnot hrest =>
      exact Nodup.cons (fun hx => hnot (List.mem_append_left _ hx)) (ih hrest)

theorem nodup_append_right {α : Type} {l1 l2 : List α} (h : Nodup (l1 ++ l2)) : Nodup l2 := by
  induction l1 with
  | nil => exact h
  | cons _ _ ih =>
    cases h with
    | cons _ hrest => exact ih hrest

theorem nodup_disjoint {α : Type} {l1 l2 : List α} (h : Nodup (l1 ++ l2))
    {x : α} (hx1 : x ∈ l1) (hx2 : x ∈ l2) : False := by
  induction l1 with
  | nil => cases hx1
  | cons y ys ih =>
    cases h with
    | cons hnot hrest =>
      simp only [List.mem_cons] at hx1
      cases hx1 with
      | inl heq =>
        subst heq
        exact hnot (List.mem_append_right _ hx2)
      | inr hmem =>
        exact ih hrest hmem

/-! ### Basic structural lemmas -/

theorem leafCount_pos (T : BTree) : 1 ≤ T.leafCount := by
  induction T with
  | leaf _ => exact Nat.le_refl 1
  | node l _ ihl _ =>
    simp only [BTree.leafCount]
    omega

theorem leaves_length (T : BTree) : T.leaves.length = T.leafCount := by
  induction T with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp [BTree.leaves, BTree.leafCount, ihl, ihr]

theorem splitters_length (T : BTree) : T.splitters.length + 1 = T.leafCount := by
  induction T with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [BTree.splitters, List.length_cons, List.length_append, BTree.leafCount]
    omega

theorem cf_mem_leaves (T : BTree) : T.cf ∈ T.leaves := by
  induction T with
  | leaf x => simp [BTree.cf, BTree.leaves]
  | node l r ihl ihr =>
    simp only [BTree.cf, BTree.leaves, List.mem_append]
    by_cases h : l.cf ≤ r.cf
    · rw [Nat.min_eq_left h]
      exact Or.inl ihl
    · have h' : r.cf ≤ l.cf := by omega
      rw [Nat.min_eq_right h']
      exact Or.inr ihr

theorem cf_le_of_mem_leaves {T : BTree} {x : Nat} (hx : x ∈ T.leaves) : T.cf ≤ x := by
  induction T with
  | leaf y =>
    simp only [BTree.leaves, List.mem_singleton] at hx
    subst hx
    exact Nat.le_refl _
  | node l r ihl ihr =>
    simp only [BTree.leaves, List.mem_append] at hx
    simp only [BTree.cf]
    cases hx with
    | inl hl => have := ihl hl; omega
    | inr hr => have := ihr hr; omega

theorem subtree_leaves_subset {S T : BTree} (h : SubtreeOf S T) :
    ∀ x ∈ S.leaves, x ∈ T.leaves := by
  induction h with
  | refl => intro x hx; exact hx
  | left _ ih => intro x hx; exact List.mem_append_left _ (ih x hx)
  | right _ ih => intro x hx; exact List.mem_append_right _ (ih x hx)

theorem subtree_nodup {S T : BTree} (h : SubtreeOf S T) (hn : Nodup T.leaves) :
    Nodup S.leaves := by
  induction h with
  | refl => exact hn
  | left _ ih => exact ih (nodup_append_left hn)
  | right _ ih => exact ih (nodup_append_right hn)

/-! ### Composition of `LTNode.filter` and `BTree.restrict` -/

theorem LTNode.filter_filter (p q : Nat → Bool) (lt : LTNode) :
    (lt.filter p).bind (LTNode.filter q) = lt.filter (fun x => p x && q x) := by
  induction lt with
  | lleaf x =>
    simp only [LTNode.filter]
    by_cases hp : p x = true <;> simp [hp, Option.bind, LTNode.filter]
  | lnode lbl l r ihl ihr =>
    simp only [LTNode.filter]
    rw [← ihl, ← ihr]
    cases hl : l.filter p <;> cases hr : r.filter p <;> simp only [Option.bind, LTNode.filter]
    · rename_i r'
      cases r'.filter q <;> rfl
    · rename_i l'
      cases l'.filter q <;> rfl

theorem LTNode.filter_congr_on_leaves {p q : Nat → Bool} {lt : LTNode}
    (h : ∀ x ∈ lt.leaves, p x = q x) : lt.filter p = lt.filter q := by
  induction lt with
  | lleaf x =>
    simp only [LTNode.filter]
    rw [h x (by simp [LTNode.leaves])]
  | lnode lbl l r ihl ihr =>
    simp only [LTNode.filter]
    have hl := ihl (fun x hx => h x (List.mem_append_left _ hx))
    have hr := ihr (fun x hx => h x (List.mem_append_right _ hx))
    rw [hl, hr]

theorem LTNode.filter_all_true {p : Nat → Bool} {lt : LTNode}
    (h : ∀ x ∈ lt.leaves, p x = true) : lt.filter p = some lt := by
  induction lt with
  | lleaf x =>
    simp [LTNode.filter, h x (by simp [LTNode.leaves])]
  | lnode lbl l r ihl ihr =>
    simp [LTNode.filter, ihl (fun x hx => h x (List.mem_append_left _ hx)),
          ihr (fun x hx => h x (List.mem_append_right _ hx))]

theorem BTree.annotate_leaves (T : BTree) : T.annotate.leaves = T.leaves := by
  induction T with
  | leaf _ => rfl
  | node l r ihl ihr => simp [BTree.annotate, LTNode.leaves, BTree.leaves, ihl, ihr]

/-! ### Prefix-Annotation Commutation Theorem -/

theorem cf_le_of_restrict_le {T T' : BTree} {m : Nat}
    (h : T.restrict (fun x => decide (x ≤ m)) = some T') : T'.cf ≤ m := by
  induction T generalizing T' with
  | leaf x =>
    simp only [BTree.restrict] at h
    split at h
    · injection h with h'
      subst h'
      rename_i hle
      simpa [BTree.cf] using of_decide_eq_true hle
    · contradiction
  | node l r ihl ihr =>
    simp only [BTree.restrict] at h
    cases hl : l.restrict (fun x => decide (x ≤ m)) <;>
    cases hr : r.restrict (fun x => decide (x ≤ m)) <;>
    rw [hl, hr] at h
    · contradiction
    · injection h with h'; subst h'; exact ihr hr
    · injection h with h'; subst h'; exact ihl hl
    · injection h with h'; subst h'
      have h1 := ihl hl
      have h2 := ihr hr
      simp only [BTree.cf]
      omega

theorem gt_cf_of_restrict_le_none {T : BTree} {m : Nat}
    (h : T.restrict (fun x => decide (x ≤ m)) = none) : m < T.cf := by
  induction T with
  | leaf x =>
    simp only [BTree.restrict] at h
    split at h
    · contradiction
    · rename_i hle
      simp only [decide_eq_true_eq] at hle
      simp only [BTree.cf]
      omega
  | node l r ihl ihr =>
    simp only [BTree.restrict] at h
    cases hl : l.restrict (fun x => decide (x ≤ m)) <;>
    cases hr : r.restrict (fun x => decide (x ≤ m)) <;>
    rw [hl, hr] at h <;> try contradiction
    have h1 := ihl hl
    have h2 := ihr hr
    simp only [BTree.cf]
    omega

theorem restrict_le_isSome_of_cf_le {T : BTree} {m : Nat} (h : T.cf ≤ m) :
    ∃ T', T.restrict (fun x => decide (x ≤ m)) = some T' := by
  cases hr : T.restrict (fun x => decide (x ≤ m)) with
  | none =>
    have := gt_cf_of_restrict_le_none hr
    omega
  | some T' => exact ⟨T', rfl⟩

theorem cf_eq_of_restrict_le {T T' : BTree} {m : Nat}
    (h : T.restrict (fun x => decide (x ≤ m)) = some T') : T.cf = T'.cf := by
  induction T generalizing T' with
  | leaf x =>
    simp only [BTree.restrict] at h
    split at h
    · injection h with h'; subst h'; rfl
    · contradiction
  | node l r ihl ihr =>
    simp only [BTree.restrict] at h
    cases hl : l.restrict (fun x => decide (x ≤ m)) <;>
    cases hr : r.restrict (fun x => decide (x ≤ m)) <;>
    rw [hl, hr] at h
    · contradiction
    · injection h with h'; subst h'
      have hnone := gt_cf_of_restrict_le_none hl
      have hle := cf_le_of_restrict_le hr
      have heq := ihr hr
      simp only [BTree.cf]
      omega
    · injection h with h'; subst h'
      have hle := cf_le_of_restrict_le hl
      have hnone := gt_cf_of_restrict_le_none hr
      have heq := ihl hl
      simp only [BTree.cf]
      omega
    · injection h with h'; subst h'
      have heql := ihl hl
      have heqr := ihr hr
      simp [BTree.cf, heql, heqr]

/-- **Prefix-Annotation Commutation Lemma:** Filtering `T.annotate` to leaves `≤ m`
    produces the exact same labeled tree as restricting the unlabeled tree `T` to
    leaves `≤ m` first and then annotating. -/
theorem filter_le_annotate_eq (T : BTree) (m : Nat) :
    T.annotate.filter (fun x => decide (x ≤ m)) =
      (T.restrict (fun x => decide (x ≤ m))).map BTree.annotate := by
  induction T with
  | leaf x =>
    simp only [BTree.annotate, LTNode.filter, BTree.restrict]
    split <;> rfl
  | node l r ihl ihr =>
    simp only [BTree.annotate, LTNode.filter, BTree.restrict]
    rw [ihl, ihr]
    cases hl : l.restrict (fun x => decide (x ≤ m)) <;>
    cases hr : r.restrict (fun x => decide (x ≤ m)) <;>
    simp only [Option.map]
    rename_i l' r'
    have hcl := cf_eq_of_restrict_le hl
    have hcr := cf_eq_of_restrict_le hr
    simp [BTree.annotate, hcl, hcr]

/-! ### Equivalence of operational top-down OLA encoding and direct prefix restriction -/

theorem olaTopDownAux_eq (k : Nat) (T : BTree) (acc : List Int) :
    olaTopDownAux k (T.annotate.filter (fun x => decide (x ≤ k))) acc =
      (List.range k).map (fun i => olaEntry T (i + 1)) ++ acc := by
  induction k generalizing acc with
  | zero =>
    simp [olaTopDownAux]
  | succ k ih =>
    have hstep :
        (T.annotate.filter (fun x => decide (x ≤ k + 1))).bind
          (LTNode.filter (fun x => x != k + 1)) =
        T.annotate.filter (fun x => decide (x ≤ k)) := by
      rw [LTNode.filter_filter]
      apply LTNode.filter_congr_on_leaves
      intro x _
      by_cases h1 : x ≤ k
      · have h2 : x ≤ k + 1 := by omega
        have h3 : (x != k + 1) = true := by
          simp only [bne_iff_ne, ne_eq]
          omega
        simp [h1, h2, h3]
      · by_cases h2 : x = k + 1
        · subst h2
          simp
        · have h3 : ¬ x ≤ k + 1 := by omega
          simp [h1, h3]
    cases hfilt : T.annotate.filter (fun x => decide (x ≤ k + 1)) with
    | none =>
      have hentry : olaEntry T (k + 1) = 0 := by
        have hmap := filter_le_annotate_eq T (k + 1)
        rw [hfilt] at hmap
        cases hr : T.restrict (fun x => decide (x ≤ k + 1)) <;>
          simp [hr] at hmap ⊢
        simp [olaEntry, hr]
      rw [hfilt] at hstep
      simp only [Option.bind] at hstep
      simp only [olaTopDownAux]
      rw [hstep, ih (0 :: acc), ← hentry]
      simp [List.range_succ]
    | some lt =>
      have hentry : (lt.siblingLabel (k + 1)).getD 0 = olaEntry T (k + 1) := by
        have hmap := filter_le_annotate_eq T (k + 1)
        rw [hfilt] at hmap
        cases hr : T.restrict (fun x => decide (x ≤ k + 1)) with
        | none => simp [hr] at hmap
        | some tm =>
          simp only [hr, Option.map, Option.some.injEq] at hmap
          simp [olaEntry, hr, hmap]
      rw [hfilt] at hstep
      simp only [Option.bind] at hstep
      simp only [olaTopDownAux, olaPruneStep]
      rw [hentry, hstep, ih (olaEntry T (k + 1) :: acc)]
      simp [List.range_succ]

/-- **Top-Down = Prefix-Restriction Equivalence:** For every tree `T` whose leaf labels lie
    in `{0, ..., n - 1}` (`n ≥ 1`), the iterative top-down leaf-pruning encoder `olaEncode T n`
    equals `olaVector T n`. -/
theorem olaEncode_eq_olaVector (T : BTree) (n : Nat) (hn : 1 ≤ n)
    (hleaves : ∀ x ∈ T.leaves, x < n) :
    olaEncode T n = olaVector T n := by
  have hall : T.annotate.filter (fun x => decide (x ≤ n - 1)) = some T.annotate := by
    apply LTNode.filter_all_true
    intro x hx
    rw [BTree.annotate_leaves] at hx
    have := hleaves x hx
    simp only [decide_eq_true_eq]
    omega
  unfold olaEncode olaVector
  rw [← hall, olaTopDownAux_eq (n - 1) T [], List.append_nil]

/-! ### Clade-Splitter Subtree Locality -/

theorem restrict_leaves_subset {p : Nat → Bool} {T T' : BTree}
    (h : T.restrict p = some T') : ∀ x ∈ T'.leaves, x ∈ T.leaves ∧ p x = true := by
  induction T generalizing T' with
  | leaf y =>
    simp only [BTree.restrict] at h
    split at h
    · injection h with h'; subst h'
      rename_i hp
      intro x hx
      simp only [BTree.leaves, List.mem_singleton] at hx
      subst hx
      exact ⟨by simp [BTree.leaves], hp⟩
    · contradiction
  | node l r ihl ihr =>
    simp only [BTree.restrict] at h
    cases hl : l.restrict p <;> cases hr : r.restrict p <;> rw [hl, hr] at h
    · contradiction
    · injection h with h'; subst h'
      intro x hx
      have ⟨hm, hp⟩ := ihr hr x hx
      exact ⟨List.mem_append_right _ hm, hp⟩
    · injection h with h'; subst h'
      intro x hx
      have ⟨hm, hp⟩ := ihl hl x hx
      exact ⟨List.mem_append_left _ hm, hp⟩
    · injection h with h'; subst h'
      intro x hx
      simp only [BTree.leaves, List.mem_append] at hx
      cases hx with
      | inl hxl =>
        have ⟨hm, hp⟩ := ihl hl x hxl
        exact ⟨List.mem_append_left _ hm, hp⟩
      | inr hxr =>
        have ⟨hm, hp⟩ := ihr hr x hxr
        exact ⟨List.mem_append_right _ hm, hp⟩

/-- If `T` has no duplicate leaves and minimum leaf `cf T = m`, then restricting `T`
    to leaves `≤ m` collapses `T` to the single leaf `.leaf m`. -/
theorem restrict_le_cf_eq_leaf {T : BTree} {m : Nat} (hn : Nodup T.leaves) (hcf : T.cf = m) :
    T.restrict (fun x => decide (x ≤ m)) = some (.leaf m) := by
  induction T with
  | leaf x =>
    simp only [BTree.cf] at hcf
    subst hcf
    simp [BTree.restrict]
  | node l r ihl ihr =>
    have hnl := nodup_append_left hn
    have hnr := nodup_append_right hn
    have hdisj : l.cf ≠ r.cf := by
      intro heq
      have h1 := cf_mem_leaves l
      have h2 := cf_mem_leaves r
      rw [← heq] at h2
      exact nodup_disjoint hn h1 h2
    simp only [BTree.cf] at hcf
    by_cases hle : l.cf ≤ r.cf
    · have hlcf : l.cf = m := by omega
      have hrcf : m < r.cf := by omega
      have hl_res := ihl hnl hlcf
      have hr_res : r.restrict (fun x => decide (x ≤ m)) = none := by
        cases hrr : r.restrict (fun x => decide (x ≤ m)) with
        | none => rfl
        | some r' =>
          have := cf_le_of_restrict_le hrr
          have heq := cf_eq_of_restrict_le hrr
          omega
      simp [BTree.restrict, hl_res, hr_res]
    · have hrcf : r.cf = m := by omega
      have hlcf : m < l.cf := by omega
      have hr_res := ihr hnr hrcf
      have hl_res : l.restrict (fun x => decide (x ≤ m)) = none := by
        cases hlr : l.restrict (fun x => decide (x ≤ m)) with
        | none => rfl
        | some l' =>
          have := cf_le_of_restrict_le hlr
          have heq := cf_eq_of_restrict_le hlr
          omega
      simp [BTree.restrict, hl_res, hr_res]

theorem annotate_eq_lleaf_iff {T : BTree} {m : Nat} :
    (T.annotate == .lleaf m) = true ↔ T = .leaf m := by
  cases T with
  | leaf x => simp [BTree.annotate]
  | node l r => simp [BTree.annotate]

theorem siblingLabel_none_of_not_mem {lt : LTNode} {m : Nat} (h : m ∉ lt.leaves) :
    lt.siblingLabel m = none := by
  induction lt with
  | lleaf x => rfl
  | lnode lbl l r ihl ihr =>
    have hl : m ∉ l.leaves := fun hx => h (List.mem_append_left _ hx)
    have hr : m ∉ r.leaves := fun hx => h (List.mem_append_right _ hx)
    have hneq_l : (l == .lleaf m) = false := by
      cases heq : (l == .lleaf m)
      · rfl
      · have : l = .lleaf m := of_decide_eq_true heq
        subst this
        exact False.elim (hl (by simp [LTNode.leaves]))
    have hneq_r : (r == .lleaf m) = false := by
      cases heq : (r == .lleaf m)
      · rfl
      · have : r = .lleaf m := of_decide_eq_true heq
        subst this
        exact False.elim (hr (by simp [LTNode.leaves]))
    simp [LTNode.siblingLabel, hneq_l, hneq_r, ihl hl, ihr hr]

/-- Key locality helper: if `S = .node sl sr` is a subtree of `T` (`Nodup T.leaves`)
    with clade-splitter `m = S.cs`, then restricting `T` to `≤ m` yields a binary tree
    `tm` (`tm ≠ .leaf m`) in which `siblingLabel m tm.annotate` is `some v` where
    `olaEntry S m = v`. -/
theorem subtree_splitter_sibling {S T : BTree} {sl sr : BTree}
    (hS : S = .node sl sr) (hsub : SubtreeOf S T) (hn : Nodup T.leaves) :
    ∃ tm v,
      T.restrict (fun x => decide (x ≤ S.cs)) = some tm ∧
      tm ≠ .leaf S.cs ∧
      tm.annotate.siblingLabel S.cs = some v ∧
      olaEntry S S.cs = v := by
  induction hsub with
  | refl =>
    subst hS
    have hnl := nodup_append_left hn
    have hnr := nodup_append_right hn
    have hdisj : sl.cf ≠ sr.cf := by
      intro heq
      exact nodup_disjoint hn (cf_mem_leaves sl) (heq ▸ cf_mem_leaves sr)
    let m := (BTree.node sl sr).cs
    have hm_def : m = max sl.cf sr.cf := rfl
    by_cases hle : sl.cf ≤ sr.cf
    · have hm : m = sr.cf := by omega
      have hsl_le : sl.cf ≤ m := by omega
      obtain ⟨slm, hslm⟩ := restrict_le_isSome_of_cf_le hsl_le
      have hsrm : sr.restrict (fun x => decide (x ≤ m)) = some (.leaf m) :=
        restrict_le_cf_eq_leaf hnr hm.symm
      have hm_not_slm : slm ≠ .leaf m := by
        intro heq
        have ⟨hmem, _⟩ := restrict_leaves_subset hslm m (by simp [heq, BTree.leaves])
        have hm_sr : m ∈ sr.leaves := hm ▸ cf_mem_leaves sr
        exact nodup_disjoint hn hmem hm_sr
      have hneq_l : (slm.annotate == .lleaf m) = false := by
        cases h : (slm.annotate == .lleaf m)
        · rfl
        · exact False.elim (hm_not_slm (annotate_eq_lleaf_iff.mp h))
      refine ⟨.node slm (.leaf m), slm.annotate.label, ?_, ?_, ?_, ?_⟩
      · simp [BTree.restrict, hslm, hsrm, m]
      · intro hcontra; cases hcontra
      · simp [BTree.annotate, LTNode.siblingLabel, hneq_l, m]
      · simp [olaEntry, BTree.restrict, hslm, hsrm, BTree.annotate, LTNode.siblingLabel, hneq_l, m]
    · have hm : m = sl.cf := by omega
      have hsr_le : sr.cf ≤ m := by omega
      obtain ⟨srm, hsrm⟩ := restrict_le_isSome_of_cf_le hsr_le
      have hslm : sl.restrict (fun x => decide (x ≤ m)) = some (.leaf m) :=
        restrict_le_cf_eq_leaf hnl hm.symm
      refine ⟨.node (.leaf m) srm, srm.annotate.label, ?_, ?_, ?_, ?_⟩
      · simp [BTree.restrict, hslm, hsrm, m]
      · intro hcontra; cases hcontra
      · simp [BTree.annotate, LTNode.siblingLabel, m]
      · simp [olaEntry, BTree.restrict, hslm, hsrm, BTree.annotate, LTNode.siblingLabel, m]
  | @left l r hsub_l ih =>
    have hnl := nodup_append_left hn
    obtain ⟨lm, v, hlm, hlm_ne, hsib_l, hola⟩ := ih hnl
    have hm_in_S : S.cs ∈ S.leaves := by
      subst hS
      simp only [BTree.cs, BTree.leaves, List.mem_append]
      by_cases h : sl.cf ≤ sr.cf
      · have hmax : max sl.cf sr.cf = sr.cf := by omega
        rw [hmax]; exact Or.inr (cf_mem_leaves sr)
      · have hmax : max sl.cf sr.cf = sl.cf := by omega
        rw [hmax]; exact Or.inl (cf_mem_leaves sl)
    have hm_in_l : S.cs ∈ l.leaves := subtree_leaves_subset hsub_l S.cs hm_in_S
    have hm_not_r : S.cs ∉ r.leaves := fun hmr => nodup_disjoint hn hm_in_l hmr
    cases hrm : r.restrict (fun x => decide (x ≤ S.cs)) with
    | none =>
      refine ⟨lm, v, ?_, hlm_ne, hsib_l, hola⟩
      simp [BTree.restrict, hlm, hrm]
    | some rm =>
      have hrm_ne : rm ≠ .leaf S.cs := by
        intro heq
        have ⟨hmr, _⟩ := restrict_leaves_subset hrm S.cs (by simp [heq, BTree.leaves])
        exact hm_not_r hmr
      have hneq_l : (lm.annotate == .lleaf S.cs) = false := by
        cases h : (lm.annotate == .lleaf S.cs)
        · rfl
        · exact False.elim (hlm_ne (annotate_eq_lleaf_iff.mp h))
      have hneq_r : (rm.annotate == .lleaf S.cs) = false := by
        cases h : (rm.annotate == .lleaf S.cs)
        · rfl
        · exact False.elim (hrm_ne (annotate_eq_lleaf_iff.mp h))
      refine ⟨.node lm rm, v, ?_, ?_, ?_, hola⟩
      · simp [BTree.restrict, hlm, hrm]
      · intro hcontra; cases hcontra
      · simp [BTree.annotate, LTNode.siblingLabel, hneq_l, hneq_r, hsib_l]
  | @right l r hsub_r ih =>
    have hnr := nodup_append_right hn
    obtain ⟨rm, v, hrm, hrm_ne, hsib_r, hola⟩ := ih hnr
    have hm_in_S : S.cs ∈ S.leaves := by
      subst hS
      simp only [BTree.cs, BTree.leaves, List.mem_append]
      by_cases h : sl.cf ≤ sr.cf
      · have hmax : max sl.cf sr.cf = sr.cf := by omega
        rw [hmax]; exact Or.inr (cf_mem_leaves sr)
      · have hmax : max sl.cf sr.cf = sl.cf := by omega
        rw [hmax]; exact Or.inl (cf_mem_leaves sl)
    have hm_in_r : S.cs ∈ r.leaves := subtree_leaves_subset hsub_r S.cs hm_in_S
    have hm_not_l : S.cs ∉ l.leaves := fun hml => nodup_disjoint hn hml hm_in_r
    cases hlm : l.restrict (fun x => decide (x ≤ S.cs)) with
    | none =>
      refine ⟨rm, v, ?_, hrm_ne, hsib_r, hola⟩
      simp [BTree.restrict, hlm, hrm]
    | some lm =>
      have hlm_ne : lm ≠ .leaf S.cs := by
        intro heq
        have ⟨hml, _⟩ := restrict_leaves_subset hlm S.cs (by simp [heq, BTree.leaves])
        exact hm_not_l hml
      have hm_not_lm : S.cs ∉ lm.annotate.leaves := by
        rw [BTree.annotate_leaves]
        intro hmlm
        exact hm_not_l (restrict_leaves_subset hlm S.cs hmlm).1
      have hsib_l_none : lm.annotate.siblingLabel S.cs = none :=
        siblingLabel_none_of_not_mem hm_not_lm
      have hneq_l : (lm.annotate == .lleaf S.cs) = false := by
        cases h : (lm.annotate == .lleaf S.cs)
        · rfl
        · exact False.elim (hlm_ne (annotate_eq_lleaf_iff.mp h))
      have hneq_r : (rm.annotate == .lleaf S.cs) = false := by
        cases h : (rm.annotate == .lleaf S.cs)
        · rfl
        · exact False.elim (hrm_ne (annotate_eq_lleaf_iff.mp h))
      refine ⟨.node lm rm, v, ?_, ?_, ?_, hola⟩
      · simp [BTree.restrict, hlm, hrm]
      · intro hcontra; cases hcontra
      · simp [BTree.annotate, LTNode.siblingLabel, hneq_l, hneq_r, hsib_l_none, hsib_r]

/-- **Clade-Splitter Locality Lemma:** If `S = .node sl sr` is a subtree of `T` (with
    pairwise distinct leaf labels), then the OLA entry `olaEntry T S.cs` of the full
    tree `T` at rank `m = S.cs` equals the local OLA entry `olaEntry S S.cs` computed
    solely inside `S`. -/
theorem olaEntry_subtree_locality {S T sl sr : BTree}
    (hS : S = .node sl sr) (hsub : SubtreeOf S T) (hn : Nodup T.leaves) :
    olaEntry T S.cs = olaEntry S S.cs := by
  obtain ⟨tm, v, htm, _, hsib, hola⟩ := subtree_splitter_sibling hS hsub hn
  have h1 : olaEntry T S.cs = v := by simp [olaEntry, htm, hsib]
  rw [h1, hola]

/-- Immediate corollary: any subtree `S = .node sl sr` shared by two well-labeled trees
    `T` and `T'` produces an identical OLA entry `olaEntry T S.cs = olaEntry T' S.cs`. -/
theorem olaEntry_eq_of_shared_subtree {S T T' sl sr : BTree}
    (hS : S = .node sl sr)
    (hsub : SubtreeOf S T) (hsub' : SubtreeOf S T')
    (hn : Nodup T.leaves) (hn' : Nodup T'.leaves) :
    olaEntry T S.cs = olaEntry T' S.cs := by
  rw [olaEntry_subtree_locality hS hsub hn, olaEntry_subtree_locality hS hsub' hn']

end OLA
