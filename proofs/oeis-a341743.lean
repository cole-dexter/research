import OMAStatements.S_oeis_a341743

/-!
# OEIS A341743: T(n, n+1) = n! * (n-4) / 8

A connected graph on `n` labelled vertices with `n+1` edges and all degrees even has degree sum
`2n+2` with every degree at least two, so exactly one vertex (the centre) has degree four and all
others have degree two. Following the degree-two vertices from a neighbour of the centre returns to
the centre, so the graph is two cycles glued at the centre, of lengths `p+1` and `q+1` with
`p, q >= 2` and `p + q + 1 = n`.

Double count: a code is a permutation `v` of `Fin n` together with `p` in `[2, n-3]`; it labels a
fixed template figure-eight `H n p` (centre `0`, first cycle `0,1,...,p`, second cycle
`0,p+1,...,n-1`). There are `n! * (n-4)` codes, every code gives a counted graph, every counted
graph arises, and the codes of a given graph correspond exactly to the ordered pairs `(a, b)` of
neighbours of the centre with `b` not on the cycle of `a`, of which there are `4 * 2 = 8`.
-/

namespace OMA.A341743Proof

open SimpleGraph

/-! ## The template figure-eight graph on `Fin n` -/

def R (n p i j : ℕ) : Prop := (j = i + 1 ∧ i ≠ p) ∨ (i = 0 ∧ (j = p ∨ j = p + 1 ∨ j + 1 = n))

def H (n p : ℕ) : SimpleGraph (Fin n) := SimpleGraph.fromRel (fun i j => R n p i.val j.val)

theorem H_adj {n p : ℕ} (i j : Fin n) :
    (H n p).Adj i j ↔ i.val ≠ j.val ∧ (R n p i.val j.val ∨ R n p j.val i.val) := by
  simp only [H, fromRel_adj, ne_eq, Fin.ext_iff]

def Φ {n : ℕ} (v : Equiv.Perm (Fin n)) (p : ℕ) : SimpleGraph (Fin n) := (H n p).comap v.symm

theorem Φ_adj {n p : ℕ} (v : Equiv.Perm (Fin n)) (i j : Fin n) :
    (Φ v p).Adj (v i) (v j) ↔ (H n p).Adj i j := by
  simp [Φ]

theorem H_nbr0 {n p : ℕ} (hp : 2 ≤ p) (hpn : p + 3 ≤ n) (i : Fin n) (hi : i.val = 0)
    (j : Fin n) :
    (H n p).Adj i j ↔ (j.val = 1 ∨ j.val = p ∨ j.val = p + 1 ∨ j.val + 1 = n) := by
  have := j.isLt
  rw [H_adj]; simp only [R]; omega

theorem H_nbr {n p : ℕ} (hp : 2 ≤ p) (hpn : p + 3 ≤ n) (i : Fin n) (hi : i.val ≠ 0) :
    ∃ a b : ℕ, a < n ∧ b < n ∧ a ≠ b ∧
      ∀ j : Fin n, (H n p).Adj i j ↔ (j.val = a ∨ j.val = b) := by
  have := i.isLt
  by_cases h1 : i.val = p + 1
  · exact ⟨0, p + 2, by omega, by omega, by omega, fun j => by
      have := j.isLt; rw [H_adj]; simp only [R]; omega⟩
  by_cases h2 : i.val = p ∨ i.val + 1 = n
  · exact ⟨i.val - 1, 0, by omega, by omega, by omega, fun j => by
      have := j.isLt; rw [H_adj]; simp only [R]; omega⟩
  · exact ⟨i.val - 1, i.val + 1, by omega, by omega, by omega, fun j => by
      have := j.isLt; rw [H_adj]; simp only [R]; omega⟩

theorem H_ncard {n p : ℕ} (hp : 2 ≤ p) (hpn : p + 3 ≤ n) (i : Fin n) :
    ((H n p).neighborSet i).ncard = if i.val = 0 then 4 else 2 := by
  split_ifs with hi
  · have e : (H n p).neighborSet i =
        {⟨1, by omega⟩, ⟨p, by omega⟩, ⟨p + 1, by omega⟩, ⟨n - 1, by omega⟩} := by
      ext j
      have := j.isLt
      simp only [mem_neighborSet, H_nbr0 hp hpn i hi, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.ext_iff]
      omega
    rw [e, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
    all_goals (simp only [ne_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.mk.injEq]; omega)
  · obtain ⟨a, b, ha, hb, hab, h⟩ := H_nbr hp hpn i hi
    have e : (H n p).neighborSet i = {⟨a, ha⟩, ⟨b, hb⟩} := by
      ext j
      simp only [mem_neighborSet, h, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
    rw [e, Set.ncard_pair]
    simp only [ne_eq, Fin.mk.injEq]
    exact hab

theorem Φ_nbr {n p : ℕ} (v : Equiv.Perm (Fin n)) (i : Fin n) :
    (Φ v p).neighborSet (v i) = v '' ((H n p).neighborSet i) := by
  ext y
  constructor
  · intro hy
    refine ⟨v.symm y, ?_, by simp⟩
    rw [mem_neighborSet, ← Φ_adj v (p := p)]
    simpa using hy
  · rintro ⟨j, hj, rfl⟩
    rw [mem_neighborSet, Φ_adj]
    exact hj

theorem Φ_ncard {n p : ℕ} (hp : 2 ≤ p) (hpn : p + 3 ≤ n) (v : Equiv.Perm (Fin n)) (i : Fin n) :
    ((Φ v p).neighborSet (v i)).ncard = if i.val = 0 then 4 else 2 := by
  rw [Φ_nbr, Set.ncard_image_of_injective _ v.injective, H_ncard hp hpn]

theorem ncard_nbr {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (G.neighborSet x).ncard = G.degree x := by
  rw [← card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]

theorem two_mul_edges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * G.edgeSet.ncard = ∑ x, (G.neighborSet x).ncard := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ← sum_degrees_eq_twice_card_edges]
  exact Finset.sum_congr rfl (fun x _ => (ncard_nbr G x).symm)

theorem sum_ite_fin {n : ℕ} (hn : 0 < n) :
    ∑ i : Fin n, (if i.val = 0 then 4 else 2) = 2 * n + 2 := by
  have h : ∀ i : Fin n,
      (if i.val = 0 then 4 else 2) = 2 + (if (⟨0, hn⟩ : Fin n) = i then 2 else 0) := by
    intro i
    by_cases h : i.val = 0
    · have : (⟨0, hn⟩ : Fin n) = i := Fin.ext h.symm
      simp [h, this]
    · have : (⟨0, hn⟩ : Fin n) ≠ i := fun e => h (by rw [← e])
      simp [h, this]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp
  ring

theorem Φ_mem {n p : ℕ} (hp : 2 ≤ p) (hpn : p + 3 ≤ n) (v : Equiv.Perm (Fin n)) :
    (Φ v p).Connected ∧ (∀ x, Even ((Φ v p).neighborSet x).ncard) ∧
      (Φ v p).edgeSet.ncard = n + 1 := by
  classical
  have hn : 0 < n := by omega
  refine ⟨?_, ?_, ?_⟩
  · have key : ∀ k (hk : k < n), (Φ v p).Reachable (v ⟨0, hn⟩) (v ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => intro hk; rfl
      | succ k ih =>
        intro hk
        by_cases h : k = p
        · apply Adj.reachable
          rw [Φ_adj, H_adj]
          simp only [R, true_and]
          omega
        · refine (ih (by omega)).trans (Adj.reachable ?_)
          rw [Φ_adj, H_adj]
          simp only [R, true_and]
          omega
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨fun x y => ?_⟩
    have hx := key (v.symm x).val (v.symm x).isLt
    have hy := key (v.symm y).val (v.symm y).isLt
    simp only [Fin.eta, Equiv.apply_symm_apply] at hx hy
    exact hx.symm.trans hy
  · intro x
    have := Φ_ncard hp hpn v (v.symm x)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    split_ifs
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
  · have h := two_mul_edges (Φ v p)
    rw [← Equiv.sum_comp v (fun x => ((Φ v p).neighborSet x).ncard)] at h
    simp only [Φ_ncard hp hpn v] at h
    rw [sum_ite_fin hn] at h
    omega

/-! ## Degrees of a graph in the counted set -/

theorem deg_analysis {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hev : ∀ v, Even (G.neighborSet v).ncard) (he : G.edgeSet.ncard = n + 1) :
    ∃ c, (G.neighborSet c).ncard = 4 ∧ ∀ x, x ≠ c → (G.neighborSet x).ncard = 2 := by
  classical
  have hsum : ∑ x, (G.neighborSet x).ncard = 2 * n + 2 := by
    rw [← two_mul_edges, he]; ring
  have hpos : ∀ x, 2 ≤ (G.neighborSet x).ncard := by
    intro x
    have h1 : 0 < (G.neighborSet x).ncard := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
      have := hG.preconnected.degree_pos_of_nontrivial x
      rw [← ncard_nbr] at this
      exact this
    obtain ⟨r, hr⟩ := hev x
    omega
  have hsum2 : ∑ x, ((G.neighborSet x).ncard - 2) = 2 := by
    have e : ∑ x, (G.neighborSet x).ncard = ∑ x, (((G.neighborSet x).ncard - 2) + 2) :=
      Finset.sum_congr rfl (fun x _ => by have := hpos x; omega)
    rw [e, Finset.sum_add_distrib] at hsum
    simp at hsum
    omega
  have hex : ∃ c, (G.neighborSet c).ncard ≠ 2 := by
    by_contra h
    push Not at h
    have : ∑ x, ((G.neighborSet x).ncard - 2) = 0 :=
      Finset.sum_eq_zero (fun x _ => by simp [h x])
    omega
  obtain ⟨c, hc⟩ := hex
  have hle : ∀ x, (G.neighborSet x).ncard - 2 ≤ 2 := fun x =>
    hsum2 ▸ Finset.single_le_sum (f := fun x => (G.neighborSet x).ncard - 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  have hc4 : (G.neighborSet c).ncard = 4 := by
    obtain ⟨r, hr⟩ := hev c
    have := hle c
    have := hpos c
    omega
  refine ⟨c, hc4, fun x hx => ?_⟩
  by_contra hx2
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun x => (G.neighborSet x).ncard - 2)
    (show ({c, x} : Finset (Fin n)) ⊆ Finset.univ from Finset.subset_univ _)
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair (Ne.symm hx), hsum2] at hsub
  obtain ⟨r, hr⟩ := hev x
  have := hpos x
  omega

/-! ## Following a vertex of degree two -/

theorem closure_all {V : Type*} {G : SimpleGraph V} (hG : G.Preconnected) (U : V → Prop)
    (hcl : ∀ x y, U x → G.Adj x y → U y) {x0 : V} (h0 : U x0) (y : V) : U y := by
  obtain ⟨w⟩ := hG x0 y
  induction w with
  | nil => exact h0
  | cons h p ih => exact ih (hcl _ _ h0 h)

section walk

variable {n : ℕ} (G : SimpleGraph (Fin n))

open Classical in
noncomputable def oth (u x : Fin n) : Fin n :=
  if h : ∃ y, G.Adj u y ∧ y ≠ x then h.choose else x

theorem oth_spec {u x : Fin n} (hu : (G.neighborSet u).ncard = 2) (hx : G.Adj u x) :
    G.Adj u (oth G u x) ∧ oth G u x ≠ x := by
  have hex : ∃ y, G.Adj u y ∧ y ≠ x := by
    by_contra hcon
    push Not at hcon
    have hsub : G.neighborSet u ⊆ {x} := fun y hy => hcon y hy
    have := Set.ncard_le_ncard hsub
    rw [hu, Set.ncard_singleton] at this
    omega
  unfold oth
  rw [dif_pos hex]
  exact hex.choose_spec

theorem two_nbrs {u x y z : Fin n} (hu : (G.neighborSet u).ncard = 2) (hx : G.Adj u x)
    (hy : G.Adj u y) (hxy : x ≠ y) (hz : G.Adj u z) : z = x ∨ z = y := by
  have hsub : ({x, y} : Set (Fin n)) ⊆ G.neighborSet u := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact hx
    · exact hy
  have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [hu, Set.ncard_pair hxy])
  have : z ∈ ({x, y} : Set (Fin n)) := by rw [heq]; exact hz
  simpa using this

theorem four_nbrs {u w1 w2 w3 w4 z : Fin n} (hu : (G.neighborSet u).ncard = 4)
    (h1 : G.Adj u w1) (h2 : G.Adj u w2) (h3 : G.Adj u w3) (h4 : G.Adj u w4)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h14 : w1 ≠ w4) (h23 : w2 ≠ w3) (h24 : w2 ≠ w4)
    (h34 : w3 ≠ w4) (hz : G.Adj u z) : z = w1 ∨ z = w2 ∨ z = w3 ∨ z = w4 := by
  have hsub : ({w1, w2, w3, w4} : Set (Fin n)) ⊆ G.neighborSet u := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have hc : ({w1, w2, w3, w4} : Set (Fin n)).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair h34]
    · simp [h23, h24]
    · simp [h12, h13, h14]
  have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [hu, hc])
  have : z ∈ ({w1, w2, w3, w4} : Set (Fin n)) := by rw [heq]; exact hz
  simpa using this

theorem oth_unique {u x y : Fin n} (hu : (G.neighborSet u).ncard = 2) (hx : G.Adj u x)
    (hy : G.Adj u y) (hyx : y ≠ x) : y = oth G u x := by
  obtain ⟨h1, h2⟩ := oth_spec G hu hx
  rcases two_nbrs G hu hx h1 h2.symm hy with h | h
  · exact absurd h hyx
  · exact h

noncomputable def W (c a : Fin n) : ℕ → Fin n
  | 0 => c
  | 1 => a
  | (k + 2) => oth G (W c a (k + 1)) (W c a k)

theorem W_zero (c a : Fin n) : W G c a 0 = c := by simp [W]

theorem W_one (c a : Fin n) : W G c a 1 = a := by simp [W]

theorem W_ss (c a : Fin n) (k : ℕ) :
    W G c a (k + 1 + 1) = oth G (W G c a (k + 1)) (W G c a k) := by
  simp [W]

open Classical in
noncomputable def ret (c a : Fin n) : ℕ :=
  if h : ∃ m, W G c a (m + 1) = c then Nat.find h else 0

end walk

section walkfacts

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c a : Fin n}

theorem W_adj (h2 : ∀ x, x ≠ c → (G.neighborSet x).ncard = 2) (hca : G.Adj c a) :
    ∀ k, (∀ j, 1 ≤ j → j ≤ k → W G c a j ≠ c) → G.Adj (W G c a k) (W G c a (k + 1)) := by
  intro k
  induction k with
  | zero => intro _; rw [W_zero, W_one]; exact hca
  | succ k ih =>
    intro hg
    have hadj := ih (fun j hj1 hj2 => hg j hj1 (by omega))
    have hne : W G c a (k + 1) ≠ c := hg (k + 1) (by omega) le_rfl
    rw [W_ss]
    exact (oth_spec G (h2 _ hne) hadj.symm).1

theorem W_ne2 (h2 : ∀ x, x ≠ c → (G.neighborSet x).ncard = 2) (hca : G.Adj c a) (k : ℕ)
    (hg : ∀ j, 1 ≤ j → j ≤ k + 1 → W G c a j ≠ c) : W G c a (k + 1 + 1) ≠ W G c a k := by
  have hadj := W_adj h2 hca k (fun j hj1 hj2 => hg j hj1 (by omega))
  have hne : W G c a (k + 1) ≠ c := hg (k + 1) (by omega) le_rfl
  rw [W_ss]
  exact (oth_spec G (h2 _ hne) hadj.symm).2

theorem W_nbrs (h2 : ∀ x, x ≠ c → (G.neighborSet x).ncard = 2) (hca : G.Adj c a) (k : ℕ)
    (hk : 1 ≤ k) (hg : ∀ j, 1 ≤ j → j ≤ k → W G c a j ≠ c) (z : Fin n)
    (hz : G.Adj (W G c a k) z) : z = W G c a (k - 1) ∨ z = W G c a (k + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hne : W G c a (k + 1) ≠ c := hg (k + 1) hk le_rfl
  have h1 := (W_adj h2 hca k (fun j hj1 hj2 => hg j hj1 (by omega))).symm
  have h3 := W_adj h2 hca (k + 1) hg
  have h13 : W G c a k ≠ W G c a (k + 1 + 1) := (W_ne2 h2 hca k hg).symm
  rw [Nat.add_sub_cancel]
  exact two_nbrs G (h2 _ hne) h1 h3 h13 hz

theorem W_inj (h2 : ∀ x, x ≠ c → (G.neighborSet x).ncard = 2) (hca : G.Adj c a) (K : ℕ)
    (hg : ∀ j, 1 ≤ j → j ≤ K → W G c a j ≠ c) :
    ∀ j, j ≤ K → ∀ i, i < j → W G c a i ≠ W G c a j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjK i hij heq
    by_cases hi0 : i = 0
    · subst hi0
      rw [W_zero] at heq
      exact hg j (by omega) hjK heq.symm
    by_cases hi1 : i + 1 = j
    · subst hi1
      exact G.ne_of_adj (W_adj h2 hca i (fun j' h1 h2' => hg j' h1 (by omega))) heq
    by_cases hi2 : i + 1 + 1 = j
    · subst hi2
      exact W_ne2 h2 hca i (fun j' h1 h2' => hg j' h1 (by omega)) heq.symm
    have hadj : G.Adj (W G c a i) (W G c a (j - 1)) := by
      rw [heq]
      have := W_adj h2 hca (j - 1) (fun j' h1 h2' => hg j' h1 (by omega))
      rw [show j - 1 + 1 = j by omega] at this
      exact this.symm
    rcases W_nbrs h2 hca i (by omega) (fun j' h1 h2' => hg j' h1 (by omega)) _ hadj with h | h
    · exact ih (j - 1) (by omega) (by omega) (i - 1) (by omega) h.symm
    · exact ih (j - 1) (by omega) (by omega) (i + 1) (by omega) h.symm

theorem W_ret (h2 : ∀ x, x ≠ c → (G.neighborSet x).ncard = 2) (hca : G.Adj c a) :
    ∃ m, W G c a (m + 1) = c := by
  by_contra hcon
  push Not at hcon
  have hg : ∀ j, 1 ≤ j → j ≤ n → W G c a j ≠ c := by
    intro j hj1 _
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    exact hcon m
  have hinj : Function.Injective (fun i : Fin (n + 1) => W G c a i.val) := by
    intro i j hij
    by_contra hne
    have hi := i.isLt
    have hj := j.isLt
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with h | h
    · exact W_inj h2 hca n hg j.val (by omega) i.val h hij
    · exact W_inj h2 hca n hg i.val (by omega) j.val h hij.symm
  have := Fintype.card_le_of_injective _ hinj
  simp at this

theorem ret_spec (h2 : ∀ x, x ≠ c → (G.neighborSet x).ncard = 2) (hca : G.Adj c a) :
    W G c a (ret G c a + 1) = c ∧ (∀ j, 1 ≤ j → j ≤ ret G c a → W G c a j ≠ c) ∧
      2 ≤ ret G c a := by
  have hex := W_ret h2 hca
  unfold ret
  rw [dif_pos hex]
  refine ⟨Nat.find_spec hex, fun j hj1 hj2 heq => ?_, ?_⟩
  · have := Nat.find_min' hex (m := j - 1) (by rw [show j - 1 + 1 = j by omega]; exact heq)
    omega
  · rw [Nat.le_find_iff]
    intro m hm
    interval_cases m
    · rw [W_one]; exact (G.ne_of_adj hca).symm
    · rw [W_ss, W_one, W_zero]
      exact (oth_spec G (h2 _ (G.ne_of_adj hca).symm) hca.symm).2

theorem ret_eq_of (r : ℕ) (hr : W G c a (r + 1) = c)
    (hlt : ∀ m, m < r → W G c a (m + 1) ≠ c) : ret G c a = r := by
  have hex : ∃ m, W G c a (m + 1) = c := ⟨r, hr⟩
  unfold ret
  rw [dif_pos hex, Nat.find_eq_iff]
  exact ⟨hr, fun m hm => hlt m hm⟩

theorem W_unique (h2 : ∀ x, x ≠ c → (G.neighborSet x).ncard = 2) (hca : G.Adj c a)
    (f : ℕ → Fin n) (K : ℕ) (hf0 : f 0 = c) (hf1 : f 1 = a)
    (hf : ∀ k, 1 ≤ k → k ≤ K → f k ≠ c ∧ G.Adj (f k) (f (k + 1)) ∧ f (k + 1) ≠ f (k - 1)) :
    ∀ k, k ≤ K + 1 → W G c a k = f k := by
  have key : ∀ k, k ≤ K → W G c a k = f k ∧ W G c a (k + 1) = f (k + 1) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨by rw [W_zero, hf0], by rw [W_one, hf1]⟩
    | succ k ih =>
      intro hk
      obtain ⟨e0, e1⟩ := ih (by omega)
      refine ⟨e1, ?_⟩
      rw [W_ss, e0, e1]
      obtain ⟨hne, hadj, hback⟩ := hf (k + 1) (by omega) hk
      have hprev : G.Adj (f (k + 1)) (f k) := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [hf0, hf1]; exact hca.symm
        · exact (hf k hk0 (by omega)).2.1.symm
      rw [Nat.add_sub_cancel] at hback
      exact (oth_unique G (h2 _ hne) hprev hadj hback).symm
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact (key 0 (Nat.zero_le _)).1
  · have := (key (k - 1) (by omega)).2
    rwa [show k - 1 + 1 = k by omega] at this

theorem W_disj {b : Fin n} (h2 : ∀ x, x ≠ c → (G.neighborSet x).ncard = 2)
    (hca : G.Adj c a) (hcb : G.Adj c b) (hba : b ≠ a) (hbp : b ≠ W G c a (ret G c a)) :
    ∀ j, 1 ≤ j → j ≤ ret G c b → ∀ i, 1 ≤ i → i ≤ ret G c a → W G c b j ≠ W G c a i := by
  obtain ⟨sret, sg, _⟩ := ret_spec h2 hca
  obtain ⟨_, tg, _⟩ := ret_spec h2 hcb
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ hjq i hi1 hip heq
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [W_one] at heq
      have hadj : G.Adj (W G c a i) c := by rw [← heq]; exact hcb.symm
      rcases W_nbrs h2 hca i hi1 (fun j' h1 h2' => sg j' h1 (by omega)) c hadj with h | h
      · by_cases hi : i = 1
        · subst hi; rw [W_one] at heq; exact hba heq
        · exact sg (i - 1) (by omega) (by omega) h.symm
      · by_cases hi : i = ret G c a
        · rw [hi] at heq; exact hbp heq
        · exact sg (i + 1) (by omega) (by omega) h.symm
    · have hadj : G.Adj (W G c a i) (W G c b j) := by
        rw [← heq]; exact (W_adj h2 hcb j (fun j' h1 h2' => tg j' h1 (by omega))).symm
      have htj : W G c b j ≠ c := tg j hj0 (by omega)
      rcases W_nbrs h2 hca i hi1 (fun j' h1 h2' => sg j' h1 (by omega)) _ hadj with h | h
      · by_cases hi : i = 1
        · subst hi; rw [Nat.sub_self, W_zero] at h; exact htj h
        · exact ih hj0 (by omega) (i - 1) (by omega) (by omega) h
      · by_cases hi : i = ret G c a
        · rw [hi, sret] at h; exact htj h
        · exact ih hj0 (by omega) (i + 1) (by omega) (by omega) h

end walkfacts

/-! ## Gluing two walks into a labelling -/

def glue {n : ℕ} (s t : ℕ → Fin n) (p : ℕ) (k : ℕ) : Fin n := if k ≤ p then s k else t (k - p)

open Classical in
noncomputable def mkPerm {n : ℕ} (g : Fin n → Fin n) : Equiv.Perm (Fin n) :=
  if h : Function.Bijective g then Equiv.ofBijective g h else Equiv.refl _

theorem mkPerm_apply {n : ℕ} (g : Fin n → Fin n) (h : Function.Bijective g) (i : Fin n) :
    mkPerm g i = g i := by
  unfold mkPerm
  rw [dif_pos h]
  rfl

theorem fig_of_walks {n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n} (s t : ℕ → Fin n) (p q : ℕ)
    (hG : G.Connected) (hc4 : (G.neighborSet c).ncard = 4) (hE : G.edgeSet.ncard = n + 1)
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (s0 : s 0 = c) (t0 : t 0 = c) (sret : s (p + 1) = c)
    (tret : t (q + 1) = c)
    (sg : ∀ j, 1 ≤ j → j ≤ p → s j ≠ c) (tg : ∀ j, 1 ≤ j → j ≤ q → t j ≠ c)
    (sadj : ∀ k, k ≤ p → G.Adj (s k) (s (k + 1))) (tadj : ∀ k, k ≤ q → G.Adj (t k) (t (k + 1)))
    (sinj : ∀ j, j ≤ p → ∀ i, i < j → s i ≠ s j) (tinj : ∀ j, j ≤ q → ∀ i, i < j → t i ≠ t j)
    (snbrs : ∀ k, 1 ≤ k → k ≤ p → ∀ z, G.Adj (s k) z → z = s (k - 1) ∨ z = s (k + 1))
    (tnbrs : ∀ k, 1 ≤ k → k ≤ q → ∀ z, G.Adj (t k) z → z = t (k - 1) ∨ z = t (k + 1))
    (disj : ∀ j, 1 ≤ j → j ≤ q → ∀ i, 1 ≤ i → i ≤ p → t j ≠ s i) :
    n = p + q + 1 ∧ Function.Bijective (fun i : Fin n => glue s t p i.val) ∧
      Φ (mkPerm (fun i : Fin n => glue s t p i.val)) p = G := by
  classical
  have g_le : ∀ k, k ≤ p → glue s t p k = s k := fun k hk => by simp [glue, hk]
  have g_gt : ∀ k, p < k → glue s t p k = t (k - p) := fun k hk => by
    simp [glue, show ¬ k ≤ p by omega]
  have hsp : G.Adj c (s p) := by have := sadj p le_rfl; rw [sret] at this; exact this.symm
  have htq : G.Adj c (t q) := by have := tadj q le_rfl; rw [tret] at this; exact this.symm
  have hca : G.Adj c (s 1) := by have := sadj 0 (by omega); rw [s0] at this; exact this
  have hcb : G.Adj c (t 1) := by have := tadj 0 (by omega); rw [t0] at this; exact this
  have ginj : ∀ i j, i ≤ p + q → j ≤ p + q → glue s t p i = glue s t p j → i = j := by
    intro i j hi hj heq
    by_contra hne
    wlog hij : i < j generalizing i j
    · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
    by_cases hjp : j ≤ p
    · rw [g_le i (by omega), g_le j hjp] at heq
      exact sinj j hjp i hij heq
    by_cases hip : i ≤ p
    · rw [g_le i hip, g_gt j (by omega)] at heq
      by_cases hi0 : i = 0
      · subst hi0; rw [s0] at heq; exact tg (j - p) (by omega) (by omega) heq.symm
      · exact disj (j - p) (by omega) (by omega) i (by omega) hip heq.symm
    · rw [g_gt i (by omega), g_gt j (by omega)] at heq
      exact tinj (j - p) (by omega) (i - p) (by omega) heq
  have gcov : ∀ x, ∃ k, k ≤ p + q ∧ glue s t p k = x := by
    refine closure_all hG.preconnected (fun x => ∃ k, k ≤ p + q ∧ glue s t p k = x) ?_
      (x0 := c) ⟨0, by omega, by rw [g_le 0 (by omega), s0]⟩
    rintro x y ⟨k, hk, rfl⟩ hxy
    by_cases hkp : p < k
    · rw [g_gt k hkp] at hxy
      rcases tnbrs (k - p) (by omega) (by omega) y hxy with h | h
      · by_cases hk1 : k - p - 1 = 0
        · refine ⟨0, by omega, ?_⟩
          rw [g_le 0 (by omega), h, hk1, s0, t0]
        · refine ⟨k - 1, by omega, ?_⟩
          rw [g_gt (k - 1) (by omega), h]
          congr 1
          omega
      · by_cases hkq : k - p = q
        · refine ⟨0, by omega, ?_⟩
          rw [g_le 0 (by omega), h, hkq, tret, s0]
        · refine ⟨k + 1, by omega, ?_⟩
          rw [g_gt (k + 1) (by omega), h]
          congr 1
          omega
    · push Not at hkp
      rw [g_le k hkp] at hxy
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [s0] at hxy
        rcases four_nbrs G hc4 hca hsp hcb htq (sinj p le_rfl 1 (by omega))
          (disj 1 le_rfl (by omega) 1 le_rfl (by omega)).symm
          (disj q (by omega) le_rfl 1 le_rfl (by omega)).symm
          (disj 1 le_rfl (by omega) p (by omega) le_rfl).symm
          (disj q (by omega) le_rfl p (by omega) le_rfl).symm
          (tinj q le_rfl 1 (by omega)) hxy with h | h | h | h
        · exact ⟨1, by omega, by rw [g_le 1 (by omega), h]⟩
        · exact ⟨p, by omega, by rw [g_le p le_rfl, h]⟩
        · exact ⟨p + 1, by omega, by rw [g_gt (p + 1) (by omega), Nat.add_sub_cancel_left, h]⟩
        · exact ⟨p + q, by omega, by rw [g_gt (p + q) (by omega), Nat.add_sub_cancel_left, h]⟩
      · rcases snbrs k hk0 hkp y hxy with h | h
        · exact ⟨k - 1, by omega, by rw [g_le (k - 1) (by omega), h]⟩
        · by_cases hkp' : k = p
          · refine ⟨0, by omega, ?_⟩
            rw [g_le 0 (by omega), h, hkp', sret, s0]
          · exact ⟨k + 1, by omega, by rw [g_le (k + 1) (by omega), h]⟩
  have hn : n = p + q + 1 := by
    have himg : (Finset.range (p + q + 1)).image (glue s t p) = Finset.univ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
      obtain ⟨k, hk, hkx⟩ := gcov x
      exact ⟨k, by omega, hkx⟩
    have hc := Finset.card_image_of_injOn (s := Finset.range (p + q + 1)) (f := glue s t p)
      (fun i hi j hj h => ginj i j (by simp at hi; omega) (by simp at hj; omega) h)
    rw [himg, Finset.card_univ, Fintype.card_fin, Finset.card_range] at hc
    exact hc
  have hbij : Function.Bijective (fun i : Fin n => glue s t p i.val) := by
    rw [← Finite.injective_iff_bijective]
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    exact Fin.ext (ginj _ _ (by omega) (by omega) h)
  refine ⟨hn, hbij, ?_⟩
  set v := mkPerm (fun i : Fin n => glue s t p i.val) with hvdef
  have hv : ∀ i, v i = glue s t p i.val := fun i => mkPerm_apply _ hbij i
  have hR : ∀ i j : ℕ, i < n → j < n → R n p i j → G.Adj (glue s t p i) (glue s t p j) := by
    rintro i j hi hj (⟨rfl, hip⟩ | ⟨rfl, hj'⟩)
    · rcases lt_or_gt_of_ne hip with h | h
      · rw [g_le i (by omega), g_le (i + 1) (by omega)]
        exact sadj i (by omega)
      · rw [g_gt i h, g_gt (i + 1) (by omega), show i + 1 - p = (i - p) + 1 by omega]
        exact tadj (i - p) (by omega)
    · rcases hj' with rfl | rfl | hj'
      · rw [g_le 0 (by omega), g_le j le_rfl, s0]
        exact hsp
      · rw [g_le 0 (by omega), g_gt (p + 1) (by omega), Nat.add_sub_cancel_left, s0]
        exact hcb
      · rw [g_le 0 (by omega), g_gt j (by omega), show j - p = q by omega, s0]
        exact htq
  have hle : Φ v p ≤ G := by
    intro x y hxy
    rw [← v.apply_symm_apply x, ← v.apply_symm_apply y, Φ_adj, H_adj] at hxy
    rw [← v.apply_symm_apply x, ← v.apply_symm_apply y, hv, hv]
    have hx := (v.symm x).isLt
    have hy := (v.symm y).isLt
    rcases hxy.2 with h | h
    · exact hR _ _ hx hy h
    · exact (hR _ _ hy hx h).symm
  have hsub : (Φ v p).edgeSet ⊆ G.edgeSet := edgeSet_subset_edgeSet.mpr hle
  have hEΦ := (Φ_mem hp2 (by omega) v).2.2
  have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [hE, hEΦ])
  exact edgeSet_inj.mp heq

/-! ## The labelling attached to a pair of starting neighbours of the centre -/

noncomputable def code {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n) (ab : Fin n × Fin n) :
    Equiv.Perm (Fin n) × ℕ :=
  (mkPerm (fun i : Fin n => glue (W G c ab.1) (W G c ab.2) (ret G c ab.1) i.val), ret G c ab.1)

theorem construct {n : ℕ} {G : SimpleGraph (Fin n)} {c a b : Fin n} (hG : G.Connected)
    (hc4 : (G.neighborSet c).ncard = 4) (h2 : ∀ x, x ≠ c → (G.neighborSet x).ncard = 2)
    (hE : G.edgeSet.ncard = n + 1) (hca : G.Adj c a) (hcb : G.Adj c b) (hba : b ≠ a)
    (hbp : b ≠ W G c a (ret G c a)) :
    n = ret G c a + ret G c b + 1 ∧ 2 ≤ ret G c a ∧ 2 ≤ ret G c b ∧
      Function.Bijective (fun i : Fin n => glue (W G c a) (W G c b) (ret G c a) i.val) ∧
      Φ (code G c (a, b)).1 (code G c (a, b)).2 = G := by
  obtain ⟨sret, sg, hp2⟩ := ret_spec h2 hca
  obtain ⟨tret, tg, hq2⟩ := ret_spec h2 hcb
  obtain ⟨hn, hbij, hΦ⟩ := fig_of_walks (W G c a) (W G c b) (ret G c a) (ret G c b) hG hc4 hE
    hp2 hq2 (W_zero G c a) (W_zero G c b) sret tret sg tg
    (fun k _ => W_adj h2 hca k (fun j h1 _ => sg j h1 (by omega)))
    (fun k _ => W_adj h2 hcb k (fun j h1 _ => tg j h1 (by omega)))
    (W_inj h2 hca _ sg) (W_inj h2 hcb _ tg)
    (fun k h1 _ => W_nbrs h2 hca k h1 (fun j h1' _ => sg j h1' (by omega)))
    (fun k h1 _ => W_nbrs h2 hcb k h1 (fun j h1' _ => tg j h1' (by omega)))
    (W_disj h2 hca hcb hba hbp)
  exact ⟨hn, hp2, hq2, hbij, hΦ⟩

theorem partner {n : ℕ} {G : SimpleGraph (Fin n)} {c a : Fin n}
    (h2 : ∀ x, x ≠ c → (G.neighborSet x).ncard = 2) (hca : G.Adj c a) :
    G.Adj c (W G c a (ret G c a)) ∧ W G c a (ret G c a) ≠ a := by
  obtain ⟨sret, sg, hp2⟩ := ret_spec h2 hca
  refine ⟨?_, ?_⟩
  · have := W_adj h2 hca (ret G c a) sg
    rw [sret] at this
    exact this.symm
  · have := W_inj h2 hca _ sg (ret G c a) le_rfl 1 (by omega)
    rw [W_one] at this
    exact this.symm

/-! ## Indices -/

def ix {n : ℕ} [NeZero n] (k : ℕ) : Fin n :=
  ⟨k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

theorem ix_val {n : ℕ} [NeZero n] {k : ℕ} (hk : k < n) : (ix k : Fin n).val = k :=
  Nat.mod_eq_of_lt hk

theorem ix_fin {n : ℕ} [NeZero n] (i : Fin n) : ix i.val = i := Fin.ext (ix_val i.isLt)

theorem vadj {n p : ℕ} [NeZero n] (v : Equiv.Perm (Fin n)) {k l : ℕ} (hk : k < n) (hl : l < n) :
    (Φ v p).Adj (v (ix k)) (v (ix l)) ↔ k ≠ l ∧ (R n p k l ∨ R n p l k) := by
  rw [Φ_adj, H_adj, ix_val hk, ix_val hl]

theorem veq {n : ℕ} [NeZero n] (v : Equiv.Perm (Fin n)) {k l : ℕ} (hk : k < n) (hl : l < n) :
    v (ix k) = v (ix l) ↔ k = l := by
  rw [v.apply_eq_iff_eq, Fin.ext_iff, ix_val hk, ix_val hl]

theorem Φ_h2 {n p : ℕ} [NeZero n] (hp : 2 ≤ p) (hpn : p + 3 ≤ n) (v : Equiv.Perm (Fin n)) :
    ∀ x, x ≠ v (ix 0) → ((Φ v p).neighborSet x).ncard = 2 := by
  intro x hx
  have := Φ_ncard hp hpn v (v.symm x)
  rw [Equiv.apply_symm_apply] at this
  rw [this, if_neg]
  intro h0
  apply hx
  rw [← Equiv.apply_symm_apply v x]
  congr 1
  exact Fin.ext (by rw [h0, ix_val (by omega)])

theorem fiber_code {n p : ℕ} [NeZero n] (hp : 2 ≤ p) (hpn : p + 3 ≤ n)
    (v : Equiv.Perm (Fin n)) :
    ret (Φ v p) (v (ix 0)) (v (ix 1)) = p ∧
    W (Φ v p) (v (ix 0)) (v (ix 1)) p = v (ix p) ∧
    code (Φ v p) (v (ix 0)) (v (ix 1), v (ix (p + 1))) = (v, p) := by
  have h2 := Φ_h2 hp hpn v
  have hca : (Φ v p).Adj (v (ix 0)) (v (ix 1)) := by
    rw [vadj v (by omega) (by omega)]; unfold R; omega
  have hcb : (Φ v p).Adj (v (ix 0)) (v (ix (p + 1))) := by
    rw [vadj v (by omega) (by omega)]; unfold R; omega
  have hW1 := W_unique h2 hca (fun k => if k ≤ p then v (ix k) else v (ix 0)) p
    (by simp) (by simp only [if_pos (show 1 ≤ p by omega)]) (by
      intro k hk1 hkK
      simp only [if_pos hkK, if_pos (show k - 1 ≤ p by omega)]
      refine ⟨?_, ?_, ?_⟩
      · rw [Ne, veq v (by omega) (by omega)]; omega
      · by_cases h : k + 1 ≤ p
        · rw [if_pos h, vadj v (by omega) (by omega)]; unfold R; omega
        · rw [if_neg h, vadj v (by omega) (by omega)]; unfold R; omega
      · by_cases h : k + 1 ≤ p
        · rw [if_pos h, Ne, veq v (by omega) (by omega)]; omega
        · rw [if_neg h, Ne, veq v (by omega) (by omega)]; omega)
  have hW2 := W_unique h2 hcb
    (fun k => if k = 0 ∨ k = n - p then v (ix 0) else v (ix (p + k))) (n - p - 1)
    (by simp) (by simp only [if_neg (show ¬ (1 = 0 ∨ 1 = n - p) by omega)]) (by
      intro k hk1 hkK
      rw [if_neg (show ¬ (k = 0 ∨ k = n - p) by omega)]
      refine ⟨?_, ?_, ?_⟩
      · rw [Ne, veq v (by omega) (by omega)]; omega
      · by_cases h : k + 1 = 0 ∨ k + 1 = n - p
        · rw [if_pos h, vadj v (by omega) (by omega)]; unfold R; omega
        · rw [if_neg h, vadj v (by omega) (by omega)]; unfold R; omega
      · by_cases h : k + 1 = 0 ∨ k + 1 = n - p
        · rw [if_pos h]
          by_cases h' : k - 1 = 0 ∨ k - 1 = n - p
          · exfalso; omega
          · rw [if_neg h', Ne, veq v (by omega) (by omega)]; omega
        · rw [if_neg h]
          by_cases h' : k - 1 = 0 ∨ k - 1 = n - p
          · rw [if_pos h', Ne, veq v (by omega) (by omega)]; omega
          · rw [if_neg h', Ne, veq v (by omega) (by omega)]; omega)
  have hr1 : ret (Φ v p) (v (ix 0)) (v (ix 1)) = p := by
    apply ret_eq_of
    · rw [hW1 (p + 1) le_rfl, if_neg (by omega)]
    · intro m hm
      rw [hW1 (m + 1) (by omega), if_pos (by omega), Ne, veq v (by omega) (by omega)]
      omega
  have hWp : W (Φ v p) (v (ix 0)) (v (ix 1)) p = v (ix p) := by
    rw [hW1 p (by omega), if_pos le_rfl]
  refine ⟨hr1, hWp, ?_⟩
  have hg : (fun i : Fin n => glue (W (Φ v p) (v (ix 0)) (v (ix 1)))
      (W (Φ v p) (v (ix 0)) (v (ix (p + 1)))) (ret (Φ v p) (v (ix 0)) (v (ix 1))) i.val) = ⇑v := by
    funext i
    have hi := i.isLt
    rw [hr1]
    unfold glue
    split_ifs with h
    · rw [hW1 i.val (by omega), if_pos h, ix_fin]
    · rw [hW2 (i.val - p) (by omega), if_neg (by omega),
        show p + (i.val - p) = i.val by omega, ix_fin]
  simp only [code]
  rw [hg, hr1, show mkPerm ⇑v = v from Equiv.ext (fun i => mkPerm_apply _ v.bijective i)]

/-! ## Counting the admissible pairs of starting neighbours -/

open Classical in
theorem card_pairs {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n) (pa : Fin n → Fin n)
    (hc4 : (G.neighborSet c).ncard = 4) (hpa : ∀ a, G.Adj c a → G.Adj c (pa a) ∧ pa a ≠ a) :
    (Finset.univ.filter (fun ab : Fin n × Fin n =>
      G.Adj c ab.1 ∧ G.Adj c ab.2 ∧ ab.2 ≠ ab.1 ∧ ab.2 ≠ pa ab.1)).card = 8 := by
  classical
  have hN : (Finset.univ.filter (fun b => G.Adj c b)).card = 4 := by
    rw [← hc4, ← Set.ncard_coe_finset]
    congr 1
    ext b
    simp
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have inner : ∀ a : Fin n,
      (∑ b : Fin n, if G.Adj c a ∧ G.Adj c b ∧ b ≠ a ∧ b ≠ pa a then 1 else 0) =
        if G.Adj c a then 2 else 0 := by
    intro a
    by_cases ha : G.Adj c a
    · rw [if_pos ha, ← Finset.card_filter]
      obtain ⟨hpa1, hpa2⟩ := hpa a ha
      have e : Finset.univ.filter (fun b => G.Adj c a ∧ G.Adj c b ∧ b ≠ a ∧ b ≠ pa a) =
          (Finset.univ.filter (fun b => G.Adj c b)) \ {a, pa a} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hsub : ({a, pa a} : Finset (Fin n)) ⊆ Finset.univ.filter (fun b => G.Adj c b) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl
        · exact ha
        · exact hpa1
      rw [e, Finset.card_sdiff_of_subset hsub, hN, Finset.card_pair_eq_two_iff.mpr hpa2.symm]
    · rw [if_neg ha]
      exact Finset.sum_eq_zero (fun b _ => by rw [if_neg (fun h => ha h.1)])
  rw [Finset.sum_congr rfl (fun a _ => inner a), ← Finset.sum_filter, Finset.sum_const, hN]
  rfl

/-! ## The double count -/

theorem count (n : ℕ) (hn : 4 ≤ n) :
    8 * OMA.S_oeis_a341743.T n (n + 1) = n.factorial * (n - 4) := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  let P : SimpleGraph (Fin n) → Prop := fun G =>
    G.Connected ∧ (∀ v, Even (G.neighborSet v).ncard) ∧ G.edgeSet.ncard = n + 1
  let Sf : Finset (SimpleGraph (Fin n)) := Finset.univ.filter P
  have hT : OMA.S_oeis_a341743.T n (n + 1) = Sf.card := by
    unfold OMA.S_oeis_a341743.T
    rw [← Set.ncard_coe_finset]
    congr 1
    ext G
    simp [Sf, P]
  let codes : Finset (Equiv.Perm (Fin n) × ℕ) := Finset.univ ×ˢ Finset.Icc 2 (n - 3)
  have hcodes : codes.card = n.factorial * (n - 4) := by
    simp only [codes, Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Nat.card_Icc]
    congr 1
  have hmaps : Set.MapsTo (fun x : Equiv.Perm (Fin n) × ℕ => Φ x.1 x.2) codes Sf := by
    rintro ⟨v, p⟩ hx
    simp only [codes, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_Icc] at hx
    simp only [Sf, P, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Φ_mem hx.1 (by omega) v
  have hfib : ∀ G ∈ Sf, (codes.filter (fun x => Φ x.1 x.2 = G)).card = 8 := by
    intro G hG
    simp only [Sf, P, Finset.mem_filter, Finset.mem_univ, true_and] at hG
    obtain ⟨hconn, hev, hE⟩ := hG
    obtain ⟨c, hc4, h2⟩ := deg_analysis (by omega) G hconn hev hE
    rw [← card_pairs G c (fun a => W G c a (ret G c a)) hc4 (fun a ha => partner h2 ha)]
    have hcen : ∀ v : Equiv.Perm (Fin n), ∀ p, 2 ≤ p → p + 3 ≤ n → Φ v p = G →
        c = v (ix 0) := by
      intro v p hp hpn hΦ
      by_contra hne
      have h4 := Φ_ncard hp hpn v (ix 0)
      rw [ix_val (by omega), if_pos rfl, hΦ, h2 _ (Ne.symm hne)] at h4
      omega
    apply Finset.card_nbij' (fun x => (x.1 (ix 1), x.1 (ix (x.2 + 1)))) (code G c)
    · rintro ⟨v, p⟩ hx
      simp only [codes, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, Finset.mem_Icc] at hx
      obtain ⟨⟨hp2, hp3⟩, hΦ⟩ := hx
      have hc := hcen v p hp2 (by omega) hΦ
      subst hΦ
      subst hc
      obtain ⟨hr, hW, _⟩ := fiber_code hp2 (by omega) v
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [vadj v (by omega) (by omega)]; unfold R; omega
      · rw [vadj v (by omega) (by omega)]; unfold R; omega
      · rw [Ne, veq v (by omega) (by omega)]; omega
      · rw [hr, hW, Ne, veq v (by omega) (by omega)]; omega
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      obtain ⟨hca, hcb, hba, hbp⟩ := hab
      obtain ⟨hn', hp2, hq2, hbij, hΦ⟩ := construct hconn hc4 h2 hE hca hcb hba hbp
      simp only [codes, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, hΦ⟩
      · simp only [code]; exact hp2
      · simp only [code]; omega
    · rintro ⟨v, p⟩ hx
      simp only [codes, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, Finset.mem_Icc] at hx
      obtain ⟨⟨hp2, hp3⟩, hΦ⟩ := hx
      have hc := hcen v p hp2 (by omega) hΦ
      subst hΦ
      subst hc
      exact (fiber_code hp2 (by omega) v).2.2
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      obtain ⟨hca, hcb, hba, hbp⟩ := hab
      obtain ⟨hn', hp2, hq2, hbij, hΦ⟩ := construct hconn hc4 h2 hE hca hcb hba hbp
      have e1 : glue (W G c a) (W G c b) (ret G c a) 1 = a := by
        unfold glue; rw [if_pos (by omega), W_one]
      have e2 : glue (W G c a) (W G c b) (ret G c a) (ret G c a + 1) = b := by
        unfold glue; rw [if_neg (by omega), Nat.add_sub_cancel_left, W_one]
      simp only [code]
      rw [mkPerm_apply _ hbij, mkPerm_apply _ hbij, ix_val (by omega), ix_val (by omega), e1, e2]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib, Finset.sum_const,
    smul_eq_mul] at hcodes
  rw [hT]
  linarith

end OMA.A341743Proof

open OMA.S_oeis_a341743 in
theorem OMA.solution : type_of% @OMA.S_oeis_a341743.main := by
  intro n hn
  have h := OMA.A341743Proof.count n hn
  have hc : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by
    rw [Nat.cast_sub hn]
    norm_num
  have h' : (8 : ℚ) * (T n (n + 1) : ℚ) = (n.factorial : ℚ) * ((n : ℚ) - 4) := by
    rw [← hc]
    exact_mod_cast h
  rw [eq_div_iff (by norm_num)]
  linarith

-- The statement statements/oeis-a341743.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
