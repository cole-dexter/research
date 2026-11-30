import OMAStatements.S_oeis_a356639

namespace OMA.A356639Disproof

open OMA.S_oeis_a356639

/-- Trial division from d with fuel f; true means no divisor m >= d with m * m <= n. -/
def tdiv (n : ℕ) : ℕ → ℕ → Bool
  | d, 0 => decide (n < d * d)
  | d, f + 1 => if n < d * d then true else if n % d = 0 then false else tdiv n (d + 1) f

theorem tdiv_true (n : ℕ) : ∀ f d, tdiv n d f = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero =>
    intro d h m hdm hmn _
    simp only [tdiv, decide_eq_true_eq] at h
    exact absurd (lt_of_lt_of_le h (Nat.mul_le_mul hdm hdm)) (not_lt.2 hmn)
  | succ f ih =>
    intro d h m hdm hmn hdiv
    simp only [tdiv] at h
    split_ifs at h with h1 h2
    · exact absurd (lt_of_lt_of_le h1 (Nat.mul_le_mul hdm hdm)) (not_lt.2 hmn)
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h m hlt hmn hdiv

theorem tdiv_false (n : ℕ) : ∀ f d, tdiv n d f = false → n < (d + f) * (d + f) →
    ∃ m, d ≤ m ∧ m * m ≤ n ∧ m ∣ n := by
  intro f
  induction f with
  | zero =>
    intro d h hb
    simp only [tdiv, decide_eq_false_iff_not] at h
    simp at hb
    exact absurd hb h
  | succ f ih =>
    intro d h hb
    simp only [tdiv] at h
    split_ifs at h with h1 h2
    · exact ⟨d, le_rfl, not_lt.1 h1, Nat.dvd_of_mod_eq_zero h2⟩
    · obtain ⟨m, hm1, hm2, hm3⟩ := ih (d + 1) h (by rw [show d + 1 + f = d + (f + 1) by omega]; exact hb)
      exact ⟨m, by omega, hm2, hm3⟩

def isPrimeB (n : ℕ) : Bool := decide (2 ≤ n) && tdiv n 2 10000

theorem prime_of_isPrimeB {n : ℕ} (h : isPrimeB n = true) : n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm hms => ?_⟩
  exact tdiv_true n 10000 2 h.2 m hm (Nat.le_sqrt.1 hms)

theorem not_prime_of_isPrimeB {n : ℕ} (h : isPrimeB n = false) (hb : n < 100040004) :
    ¬ n.Prime := by
  intro hp
  simp only [isPrimeB, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  rcases h with h | h
  · exact h hp.two_le
  · obtain ⟨m, hm1, hm2, hm3⟩ := tdiv_false n 10000 2 h (by norm_num; omega)
    rcases hp.eq_one_or_self_of_dvd m hm3 with h1 | h1
    · omega
    · subst h1
      nlinarith

/-- Search for the least y > x with s + y^2 prime, with fuel. -/
def nextC (x s : ℕ) : ℕ → Option ℕ
  | 0 => none
  | f + 1 =>
    if s + (x + 1) ^ 2 < 100040004 then
      (if isPrimeB (s + (x + 1) ^ 2) then some (x + 1) else nextC (x + 1) s f)
    else none

theorem nextC_spec (s : ℕ) : ∀ f x y, nextC x s f = some y →
    x < y ∧ (s + y ^ 2).Prime ∧ ∀ z, x < z → z < y → ¬ (s + z ^ 2).Prime := by
  intro f
  induction f with
  | zero => intro x y h; simp [nextC] at h
  | succ f ih =>
    intro x y h
    simp only [nextC] at h
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq] at h
      subst h
      refine ⟨by omega, prime_of_isPrimeB h2, fun z hz1 hz2 => by omega⟩
    · obtain ⟨a1, a2, a3⟩ := ih (x + 1) y h
      refine ⟨by omega, a2, fun z hz1 hz2 => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hz1) with rfl | hlt
      · exact not_prime_of_isPrimeB (by simpa using h2) h1
      · exact a3 z hlt hz2

theorem step_eq {x s f y : ℕ} (h : nextC x s f = some y) : step (x, s) = (y, s + y ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := nextC_spec s f x y h
  have hy : sInf {z : ℕ | (x, s).1 < z ∧ ((x, s).2 + z ^ 2).Prime} = y := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨h1, h2⟩
    · refine le_csInf ⟨y, show (x, s).1 < y ∧ ((x, s).2 + y ^ 2).Prime from ⟨h1, h2⟩⟩ ?_
      rintro z ⟨hz1, hz2⟩
      by_contra hc
      exact h3 z hz1 (not_le.1 hc) hz2
  simp only [step, hy]

def chainOK : List (ℕ × ℕ) → Bool
  | a :: b :: t => (nextC a.1 a.2 1000 == some b.1) && (b.2 == a.2 + b.1 ^ 2) && chainOK (b :: t)
  | _ => true

theorem chain_spec : ∀ (l : List (ℕ × ℕ)) (k : ℕ) (p : ℕ × ℕ), chainOK (p :: l) = true →
    st k = p → ∀ i, i ≤ l.length → st (k + i) = (p :: l).getD i (0, 0) := by
  intro l
  induction l with
  | nil =>
    intro k p _ hk i hi
    simp at hi
    subst hi
    simpa using hk
  | cons b t ih =>
    intro k p h hk i hi
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hst : st (k + 1) = b := by
      show step (st k) = b
      rw [hk]
      obtain ⟨x, s⟩ := p
      rw [step_eq h1]
      obtain ⟨y, s'⟩ := b
      simp only at h2 ⊢
      rw [h2]
    rcases i with _ | i
    · simpa using hk
    · have := ih (k + 1) b h3 hst i (by simp at hi; omega)
      rw [show k + (i + 1) = k + 1 + i by omega, this]
      simp

def vals : List (ℕ × ℕ) := [(1, 1), (2, 5), (6, 41), (24, 617), (36, 1913), (42, 3677), (48, 5981), (66, 10337), (78, 16421), (126, 32297), (138, 51341), (144, 72077), (162, 98321), (210, 142421), (264, 212117), (276, 288293), (288, 371237), (294, 457673), (336, 570569), (390, 722669), (420, 899069), (462, 1112513), (498, 1360517), (504, 1614533), (510, 1874633), (534, 2159789), (540, 2451389), (570, 2776289), (618, 3158213), (630, 3555113), (642, 3967277), (660, 4402877), (690, 4878977), (702, 5371781), (744, 5925317), (780, 6533717), (840, 7239317), (882, 8017241), (906, 8838077), (984, 9806333), (1002, 10810337), (1008, 11826401), (1020, 12866801), (1044, 13956737), (1050, 15059237), (1086, 16238633), (1140, 17538233), (1176, 18921209), (1188, 20332553), (1278, 21965837), (1290, 23629937), (1308, 25340801), (1320, 27083201), (1470, 29244101), (1770, 32377001), (1806, 35638637), (1860, 39098237), (1914, 42761633)]

theorem chain_vals : chainOK vals = true := by decide +kernel

theorem st_vals (i : ℕ) (hi : i ≤ 57) : st i = vals.getD i (0, 0) := by
  have h := chain_spec vals.tail 0 (1, 1) chain_vals rfl i (by simp [vals]; omega)
  simpa [vals] using h

def g (k : ℕ) : ℕ := (vals.getD (k - 1) (0, 0)).1

theorem A_eq (k : ℕ) (hk : k ∈ Finset.Icc 1 58) : A137326 k = g k := by
  simp only [Finset.mem_Icc] at hk
  simp only [A137326, g]
  rw [st_vals (k - 1) (by omega)]

theorem g_mono : ∀ k ∈ Finset.Icc 2 58, g (k - 1) ≤ g k := by decide +kernel

theorem not_dvd : ¬ (∏ k ∈ Finset.Icc 2 58, (g k - g (k - 1))) ∣ ∏ k ∈ Finset.Icc 1 58, g k := by
  decide +kernel

theorem no_int (c : ℕ) : S A137326 58 ≠ (c : ℚ) := by
  intro h
  have e1 : (∏ k ∈ Finset.Icc 1 58, (A137326 k : ℚ)) = ((∏ k ∈ Finset.Icc 1 58, g k : ℕ) : ℚ) := by
    push_cast
    exact Finset.prod_congr rfl (fun k hk => by rw [A_eq k hk])
  have e2 : (∏ k ∈ Finset.Icc 2 58, ((A137326 k : ℚ) - (A137326 (k - 1) : ℚ))) =
      ((∏ k ∈ Finset.Icc 2 58, (g k - g (k - 1)) : ℕ) : ℚ) := by
    push_cast
    refine Finset.prod_congr rfl (fun k hk => ?_)
    have hk' : k - 1 ∈ Finset.Icc 1 58 := by
      simp only [Finset.mem_Icc] at hk ⊢; omega
    have hk'' : k ∈ Finset.Icc 1 58 := by
      simp only [Finset.mem_Icc] at hk ⊢; omega
    rw [A_eq k hk'', A_eq (k - 1) hk', Nat.cast_sub (g_mono k hk)]
  have hQ : (0 : ℚ) < ((∏ k ∈ Finset.Icc 2 58, (g k - g (k - 1)) : ℕ) : ℚ) := by
    have : 0 < ∏ k ∈ Finset.Icc 2 58, (g k - g (k - 1)) := by decide +kernel
    exact_mod_cast this
  simp only [S] at h
  rw [e1, e2, div_eq_iff hQ.ne'] at h
  apply not_dvd
  refine ⟨c, ?_⟩
  exact_mod_cast h.trans (mul_comm _ _)

end OMA.A356639Disproof

open OMA.S_oeis_a356639 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a356639.main) := by
  rintro ⟨⟨c, -, -, hc⟩, -⟩
  exact OMA.A356639Disproof.no_int (c 58) (hc 58 (by norm_num))

-- The statement statements/oeis-a356639.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).

-- Re-checked against the proof now on main (tools/prooflen.py: shorter, 5239 against 14825).
