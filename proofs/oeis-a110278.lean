import OMAStatements.S_oeis_a110278
import Mathlib

/-!
# A110278 is infinite

Both greedy deficiencies vanish on the family `n = 81081 * p`, `p` prime, `p > 81081`,
`p ≡ 19 (mod 20)`:
* `greedyDeficiency (20 * k) = 0` whenever `3 ∤ k` (take `n/2, n/4, n/5`, then `n/20`);
* `greedyDeficiency (N * p) = 0` whenever `greedyDeficiency N = 0` and `p > N` is prime
  (the divisors `≥ p` of `N * p` are the proper divisors of `N` scaled by `p`);
* `greedyDeficiency 81081 = 0` by kernel evaluation.
Dirichlet's theorem supplies infinitely many such primes.
-/

namespace OMA.A110278Proof

open OMA.S_oeis_a110278

/-- One greedy step. -/
def step (rem d : ℕ) : ℕ := if d ≤ rem then rem - d else rem

/-- Proper divisors of `m` in decreasing order. -/
def D (m : ℕ) : List ℕ :=
  ((List.range m).filter (fun d => decide (1 ≤ d ∧ d ∣ m))).reverse

theorem gd_eq (m : ℕ) : greedyDeficiency m = (D m).foldl step m := rfl

theorem mem_D {m d : ℕ} : d ∈ D m ↔ d < m ∧ 1 ≤ d ∧ d ∣ m := by
  simp [D]

theorem pos_of_mem_D {m d : ℕ} (h : d ∈ D m) : 0 < d := (mem_D.1 h).2.1

theorem sorted_D (m : ℕ) : (D m).Pairwise (fun a b => b < a) := by
  unfold D
  rw [List.pairwise_reverse]
  exact (List.pairwise_lt_range (n := m)).filter _

/-- A strictly decreasing list splits at any threshold. -/
theorem split_desc (t : ℕ) : ∀ (l : List ℕ), l.Pairwise (fun a b => b < a) →
    l = l.filter (fun d => decide (t ≤ d)) ++ l.filter (fun d => decide (d < t))
  | [], _ => by simp
  | x :: xs, h => by
    have hx : ∀ y ∈ xs, y < x := (List.pairwise_cons.1 h).1
    have hxs := (List.pairwise_cons.1 h).2
    by_cases htx : t ≤ x
    · have h1 : ¬ x < t := by omega
      have ih := split_desc t xs hxs
      simp only [List.filter_cons, htx, h1, decide_true, decide_false, if_true,
        List.cons_append]
      simp only [Bool.false_eq_true, if_false]
      exact congrArg _ ih
    · have h1 : x < t := by omega
      have e1 : xs.filter (fun d => decide (t ≤ d)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        have := hx y hy
        simp only [decide_eq_true_eq]
        omega
      have e2 : xs.filter (fun d => decide (d < t)) = xs := by
        rw [List.filter_eq_self]
        intro y hy
        have := hx y hy
        simp only [decide_eq_true_eq]
        omega
      simp only [List.filter_cons, htx, h1, decide_true, decide_false, if_true, e1, e2]
      simp only [Bool.false_eq_true, if_false]
      rfl

/-- Strictly decreasing lists with the same members are equal. -/
theorem uniq_desc : ∀ (l₁ l₂ : List ℕ), l₁.Pairwise (fun a b => b < a) →
    l₂.Pairwise (fun a b => b < a) → (∀ d, d ∈ l₁ ↔ d ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, h => by
    have := (h y).2 (by simp)
    simp at this
  | x :: xs, [], _, _, h => by
    have := (h x).1 (by simp)
    simp at this
  | x :: xs, y :: ys, h₁, h₂, h => by
    have hx : ∀ z ∈ xs, z < x := (List.pairwise_cons.1 h₁).1
    have hy : ∀ z ∈ ys, z < y := (List.pairwise_cons.1 h₂).1
    have hxy : x = y := by
      have a1 : x ∈ y :: ys := (h x).1 (by simp)
      have a2 : y ∈ x :: xs := (h y).2 (by simp)
      rcases List.mem_cons.1 a1 with e | e
      · exact e
      · rcases List.mem_cons.1 a2 with e' | e'
        · exact e'.symm
        · have := hx y e'
          have := hy x e
          omega
    subst hxy
    have : xs = ys := by
      apply uniq_desc xs ys (List.pairwise_cons.1 h₁).2 (List.pairwise_cons.1 h₂).2
      intro d
      constructor
      · intro hd
        have := (h d).1 (List.mem_cons_of_mem _ hd)
        rcases List.mem_cons.1 this with e | e
        · have := hx d hd
          omega
        · exact e
      · intro hd
        have := (h d).2 (List.mem_cons_of_mem _ hd)
        rcases List.mem_cons.1 this with e | e
        · have := hy d hd
          omega
        · exact e
    rw [this]

theorem fold_zero : ∀ (l : List ℕ), (∀ d ∈ l, 0 < d) → l.foldl step 0 = 0
  | [], _ => rfl
  | x :: xs, h => by
    have hx : 0 < x := h x (by simp)
    have : step 0 x = 0 := by
      unfold step
      split_ifs <;> omega
    simp only [List.foldl_cons, this]
    exact fold_zero xs (fun d hd => h d (List.mem_cons_of_mem _ hd))

/-- With remainder `k`, a decreasing list containing `k` is reduced to zero. -/
theorem fold_hit (k : ℕ) : ∀ (l : List ℕ), l.Pairwise (fun a b => b < a) →
    (∀ d ∈ l, 0 < d) → k ∈ l → l.foldl step k = 0
  | [], _, _, hk => by simp at hk
  | x :: xs, h, hp, hk => by
    have hx : ∀ z ∈ xs, z < x := (List.pairwise_cons.1 h).1
    have hp' : ∀ d ∈ xs, 0 < d := fun d hd => hp d (List.mem_cons_of_mem _ hd)
    rcases List.mem_cons.1 hk with e | e
    · subst e
      have : step k k = 0 := by
        unfold step
        split_ifs <;> omega
      simp only [List.foldl_cons, this]
      exact fold_zero xs hp'
    · have hlt := hx k e
      have : step k x = k := by
        unfold step
        split_ifs <;> omega
      simp only [List.foldl_cons, this]
      exact fold_hit k xs (List.pairwise_cons.1 h).2 hp' e

theorem fold_scale (p : ℕ) (hp : 0 < p) : ∀ (l : List ℕ) (r : ℕ),
    (l.map (fun d => d * p)).foldl step (r * p) = l.foldl step r * p
  | [], r => rfl
  | x :: xs, r => by
    have : step (r * p) (x * p) = step r x * p := by
      unfold step
      by_cases hxr : x ≤ r
      · have : x * p ≤ r * p := Nat.mul_le_mul_right p hxr
        simp only [hxr, this, if_true, Nat.sub_mul]
      · have : ¬ x * p ≤ r * p := by
          intro hle
          exact hxr (Nat.le_of_mul_le_mul_right hle hp)
        simp only [hxr, this, if_false]
    simp only [List.map_cons, List.foldl_cons, this]
    exact fold_scale p hp xs (step r x)

/-- Multiples of 20 that are not multiples of 3 have greedy deficiency zero. -/
theorem gd_twenty (k : ℕ) (hk : 0 < k) (h3 : k % 3 ≠ 0) : greedyDeficiency (20 * k) = 0 := by
  rw [gd_eq]
  have hs := sorted_D (20 * k)
  have hsplit := split_desc (4 * k) (D (20 * k)) hs
  have hhi : (D (20 * k)).filter (fun d => decide (4 * k ≤ d)) = [10 * k, 5 * k, 4 * k] := by
    apply uniq_desc
    · exact hs.filter _
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.Pairwise.nil, and_true]
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        rcases ha with rfl | rfl <;> omega
      · intro a ha
        subst ha
        omega
      · intro a ha
        exact absurd ha (by simp)
    · intro d
      simp only [List.mem_filter, mem_D, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
        or_false]
      constructor
      · rintro ⟨⟨hlt, h1, c, hc⟩, hge⟩
        have hc5 : c ≤ 5 := by
          by_contra hcon
          have : 6 ≤ c := by omega
          have : d * 6 ≤ d * c := Nat.mul_le_mul_left d this
          omega
        have hc2 : 2 ≤ c := by
          by_contra hcon
          have : c ≤ 1 := by omega
          have : d * c ≤ d * 1 := Nat.mul_le_mul_left d this
          omega
        interval_cases c <;> omega
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨by omega, by omega, 2, by ring⟩, by omega⟩
        · exact ⟨⟨by omega, by omega, 4, by ring⟩, by omega⟩
        · exact ⟨⟨by omega, by omega, 5, by ring⟩, by omega⟩
  rw [hsplit, hhi, List.foldl_append]
  have e1 : step (20 * k) (10 * k) = 10 * k := by
    unfold step
    split_ifs <;> omega
  have e2 : step (10 * k) (5 * k) = 5 * k := by
    unfold step
    split_ifs <;> omega
  have e3 : step (5 * k) (4 * k) = k := by
    unfold step
    split_ifs <;> omega
  simp only [List.foldl_cons, List.foldl_nil, e1, e2, e3]
  apply fold_hit
  · exact hs.filter _
  · intro d hd
    exact pos_of_mem_D (List.mem_filter.1 hd).1
  · simp only [List.mem_filter, mem_D, decide_eq_true_eq]
    exact ⟨⟨by omega, by omega, 20, by ring⟩, by omega⟩

/-- Scaling by a large prime preserves greedy deficiency zero. -/
theorem gd_scale (N p : ℕ) (hN : 0 < N) (hp : p.Prime) (hNp : N < p)
    (h0 : greedyDeficiency N = 0) : greedyDeficiency (N * p) = 0 := by
  rw [gd_eq] at h0 ⊢
  have hs := sorted_D (N * p)
  have hsplit := split_desc p (D (N * p)) hs
  have hhi : (D (N * p)).filter (fun d => decide (p ≤ d)) = (D N).map (fun d => d * p) := by
    apply uniq_desc
    · exact hs.filter _
    · rw [List.pairwise_map]
      refine (sorted_D N).imp ?_
      intro a b hab
      exact Nat.mul_lt_mul_of_pos_right hab hp.pos
    · intro d
      simp only [List.mem_filter, mem_D, decide_eq_true_eq, List.mem_map]
      constructor
      · rintro ⟨⟨hlt, h1, hdvd⟩, hge⟩
        have hpd : p ∣ d := by
          by_contra hnd
          have hcop : Nat.Coprime d p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd).symm
          have hdN : d ∣ N := hcop.dvd_of_dvd_mul_right hdvd
          have := Nat.le_of_dvd hN hdN
          omega
        obtain ⟨e, rfl⟩ := hpd
        refine ⟨e, ⟨?_, ?_, ?_⟩, by ring⟩
        · have : e * p < N * p := by
            rw [Nat.mul_comm e p]
            exact hlt
          exact Nat.lt_of_mul_lt_mul_right this
        · rcases Nat.eq_zero_or_pos e with h | h
          · subst h
            omega
          · exact h
        · have : e * p ∣ N * p := by
            rw [Nat.mul_comm e p]
            exact hdvd
          exact Nat.dvd_of_mul_dvd_mul_right hp.pos this
      · rintro ⟨e, ⟨hlt, h1, hdvd⟩, rfl⟩
        refine ⟨⟨Nat.mul_lt_mul_of_pos_right hlt hp.pos, ?_, Nat.mul_dvd_mul_right hdvd p⟩, ?_⟩
        · exact Nat.mul_pos h1 hp.pos
        · exact Nat.le_mul_of_pos_left p h1
  rw [hsplit, hhi, List.foldl_append, fold_scale p hp.pos, h0, Nat.zero_mul]
  apply fold_zero
  intro d hd
  exact pos_of_mem_D (List.mem_filter.1 hd).1

theorem seed : greedyDeficiency 81081 = 0 := by decide +kernel

end OMA.A110278Proof

open OMA.S_oeis_a110278 OMA.A110278Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a110278.main := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p, hgt, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max a 81081) (q := 20) (a := 19) (by norm_num)
      (by norm_num)
  have hpa : a < p := lt_of_le_of_lt (le_max_left _ _) hgt
  have hpN : 81081 < p := lt_of_le_of_lt (le_max_right _ _) hgt
  have hm : p % 20 = 19 := hmod
  refine ⟨81081 * p, ⟨?_, ⟨0, ?_⟩, ⟨0, ?_⟩⟩, ?_⟩
  · have := hp.pos
    omega
  · rw [gd_scale 81081 p (by norm_num) hp hpN seed]
    rfl
  · have h20 : 81081 * p + 1 = 20 * ((81081 * p + 1) / 20) := by omega
    rw [h20, gd_twenty _ (by omega) (by omega)]
    rfl
  · have := hp.pos
    omega
