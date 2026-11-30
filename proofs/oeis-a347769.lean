import OMAStatements.S_oeis_a347769

namespace OMA.A347769Aux

open OMA.S_oeis_a347769

theorem aliquot_zero : aliquot 0 = 0 := by simp [aliquot]
theorem aliquot_one : aliquot 1 = 0 := by simp [aliquot]
theorem aliquot_prime {p : ℕ} (hp : p.Prime) : aliquot p = 1 := by
  simp [aliquot, hp.properDivisors]

theorem bdd_of_rep (x i j : ℕ) (hij : i < j) (h : aliquot^[i] x = aliquot^[j] x) :
    ∃ B : ℕ, ∀ k : ℕ, aliquot^[k] x ≤ B := by
  have key : ∀ k, ∃ m < j, aliquot^[k] x = aliquot^[m] x := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < j
      · exact ⟨k, hk, rfl⟩
      · push Not at hk
        obtain ⟨m, hm, e⟩ := ih (k - j + i) (by omega)
        refine ⟨m, hm, ?_⟩
        rw [← e, show k = (k - j) + j by omega, Function.iterate_add_apply, ← h,
          ← Function.iterate_add_apply]
        congr 1; omega
  refine ⟨∑ m ∈ Finset.range j, aliquot^[m] x, fun k => ?_⟩
  obtain ⟨m, hm, e⟩ := key k
  rw [e]
  exact Finset.single_le_sum (f := fun m => aliquot^[m] x) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 hm)

theorem inj_of_unbdd (x : ℕ) (hx : ∀ B : ℕ, ∃ k, B < aliquot^[k] x) :
    Function.Injective (fun k => aliquot^[k] x) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨B, hB⟩ := bdd_of_rep x i j hlt hij
    obtain ⟨k, hk⟩ := hx B; exact absurd (hB k) (by omega)
  · obtain ⟨B, hB⟩ := bdd_of_rep x j i hlt hij.symm
    obtain ⟨k, hk⟩ := hx B; exact absurd (hB k) (by omega)

theorem new_of_lt (a : ℕ → ℕ) (ha : IsA347769 a) : ∀ n, ∀ j < n, a j ≠ a n := by
  obtain ⟨h0, h1, hr⟩ := ha
  intro n j hj
  by_cases hn : 2 ≤ n
  · by_cases hex : ∃ j < n, a j = aliquot (a (n - 1))
    · exact ((hr n hn).2 hex).1 j hj
    · push Not at hex
      rw [(hr n hn).1 hex]; exact hex j hj
  · interval_cases n
    · omega
    · interval_cases j; rw [h0, h1]; omega

theorem inj (a : ℕ → ℕ) (ha : IsA347769 a) : Function.Injective a := by
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (new_of_lt a ha j i h)
  · exact h
  · exact absurd hij.symm (new_of_lt a ha i j h)

theorem surj_of_CD (a : ℕ → ℕ) (ha : IsA347769 a) (hcd : CatalanDickson) :
    Function.Surjective a := by
  have hinj := inj a ha
  obtain ⟨h0, h1, hr⟩ := ha
  -- infinitely many least-missing steps
  have hinf : ∀ N, ∃ n, N ≤ n ∧ 2 ≤ n ∧ ∃ j < n, a j = aliquot (a (n - 1)) := by
    intro N
    by_contra hcon
    push Not at hcon
    have hstep : ∀ i, a (N + 1 + i) = aliquot^[i] (a (N + 1)) := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        have hn : 2 ≤ N + 1 + (i + 1) := by omega
        have e := (hr _ hn).1 (fun j hj => hcon _ (by omega) hn j hj)
        rw [e, show N + 1 + (i + 1) - 1 = N + 1 + i by omega, ih,
          Function.iterate_succ_apply']
    obtain ⟨B, hB⟩ := hcd (a (N + 1))
    have hi : Function.Injective (fun i : Fin (B + 2) => (⟨aliquot^[i.val] (a (N + 1)),
        Nat.lt_succ_of_le (hB _)⟩ : Fin (B + 1))) := by
      intro i i' e
      simp only [Fin.mk.injEq] at e
      rw [← hstep, ← hstep] at e
      exact Fin.ext (by have := hinj e; omega)
    have := Fintype.card_le_of_injective _ hi
    simp at this
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    choose t ht using ih
    let N := ∑ m' ∈ (Finset.range m).attach, (t m'.1 (Finset.mem_range.1 m'.2) + 1)
    have hN : ∀ m' (hm' : m' < m), t m' hm' < N := by
      intro m' hm'
      have := Finset.single_le_sum
        (f := fun m'' : {x // x ∈ Finset.range m} => t m''.1 (Finset.mem_range.1 m''.2) + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_attach _ ⟨m', Finset.mem_range.2 hm'⟩)
      simp only at this
      omega
    obtain ⟨n, hNn, hn2, hex⟩ := hinf N
    by_contra hnot
    push Not at hnot
    have hl := (hr n hn2).2 hex
    have hle : a n ≤ m := hl.2 (fun j _ => hnot j)
    have hlt : a n < m := lt_of_le_of_ne hle (hnot n)
    exact hl.1 (t (a n) hlt) (lt_of_lt_of_le (hN _ hlt) hNn) (ht _ hlt)

theorem CD_of_surj (a : ℕ → ℕ) (ha : IsA347769 a) (hs : Function.Surjective a) :
    CatalanDickson := by
  have hinj := inj a ha
  obtain ⟨h0, h1, hr⟩ := ha
  intro x
  by_contra hcon
  push Not at hcon
  set y : ℕ → ℕ := fun k => aliquot^[k] x with hy
  have hyi : Function.Injective y := inj_of_unbdd x hcon
  have hysucc : ∀ k, y (k + 1) = aliquot (y k) := fun k => Function.iterate_succ_apply' _ _ _
  choose T hT using fun k => hs (y k)
  have hTi : Function.Injective T := fun i j e => hyi (by rw [← hT, ← hT, e])
  have hL : ∀ k, T (k + 1) = T k + 1 ∨ T (k + 1) < T k := by
    intro k
    have hTk : 1 ≤ T k := by
      by_contra h0'
      have e : T k = 0 := by omega
      have e1 : y k = 0 := by rw [← hT, e, h0]
      have e2 : y (k + 1) = 0 := by rw [hysucc, e1, aliquot_zero]
      exact absurd (hyi (e1.trans e2.symm)) (by omega)
    have hn : 2 ≤ T k + 1 := by omega
    have hprev : a (T k + 1 - 1) = y k := by rw [show T k + 1 - 1 = T k by omega, hT]
    by_cases hex : ∃ j < T k + 1, a j = aliquot (a (T k + 1 - 1))
    · right
      obtain ⟨j, hj, e⟩ := hex
      rw [hprev, ← hysucc, ← hT] at e
      have := hinj e
      subst this
      have hne : T (k + 1) ≠ T k := fun e' => by have := hTi e'; omega
      omega
    · left
      push Not at hex
      have e := (hr _ hn).1 hex
      rw [hprev, ← hysucc, ← hT] at e
      exact (hinj e).symm
  have hnodec : ∀ k, T (k + 1) = T k + 1 := by
    intro k
    rcases hL k with h | h
    · exact h
    exfalso
    have hall : ∀ i, T (k + 1 + i) < T k := by
      intro i
      induction i with
      | zero => simpa using h
      | succ i ih =>
        rcases hL (k + 1 + i) with h' | h'
        · rw [show k + 1 + (i + 1) = k + 1 + i + 1 by omega, h']
          have hne : T (k + 1 + i + 1) ≠ T k := fun e' => by have := hTi e'; omega
          rw [h'] at hne
          omega
        · rw [show k + 1 + (i + 1) = k + 1 + i + 1 by omega]; omega
    have hi : Function.Injective (fun i : Fin (T k + 1) =>
        (⟨T (k + 1 + i.val), hall i.val⟩ : Fin (T k))) := by
      intro i i' e
      simp only [Fin.mk.injEq] at e
      exact Fin.ext (by have := hTi e; omega)
    have := Fintype.card_le_of_injective _ hi
    simp at this
  have hTk : ∀ k, T k = T 0 + k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hnodec, ih]; omega
  -- a large prime is never hit
  set M := ∑ i ∈ Finset.range (T 0), a i
  obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (M + 1)
  obtain ⟨m, hm⟩ := hs p
  by_cases hmT : m < T 0
  · have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hmT)
    omega
  · push Not at hmT
    have e : y (m - T 0) = p := by rw [← hT, hTk, show T 0 + (m - T 0) = m by omega, hm]
    have e1 : y (m - T 0 + 1) = 1 := by rw [hysucc, e, aliquot_prime hp]
    have e2 : y (m - T 0 + 2) = 0 := by rw [hysucc, e1, aliquot_one]
    have e3 : y (m - T 0 + 3) = 0 := by rw [hysucc, e2, aliquot_zero]
    have := hyi (e2.trans e3.symm)
    omega

theorem main_aux : ∀ a : ℕ → ℕ, IsA347769 a → (Function.Bijective a ↔ CatalanDickson) := by
  intro a ha
  exact ⟨fun hb => CD_of_surj a ha hb.2, fun hcd => ⟨inj a ha, surj_of_CD a ha hcd⟩⟩

end OMA.A347769Aux

open OMA.S_oeis_a347769 in
theorem OMA.solution : type_of% @OMA.S_oeis_a347769.main :=
  OMA.A347769Aux.main_aux

-- The statement statements/oeis-a347769.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
