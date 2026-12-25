import Mathlib

/-!
# Three interpretations of the Goldbach encoding

Proofs by Cole Dexter (@cole-dexter) and GPT-6 via Codex.
OEIS entries A104772 and A104774, https://oeis.org/A104772 and https://oeis.org/A104774.

The first model treats the encoder as a relation with a partial selection function.
The second and third models use definitions adapted from the following proposed
Left to Solve statements, credited to the respective contributors under Apache 2.0.

* @dylanclarke79-tech, https://github.com/lefttosolve2/open-math-agents/pull/161840
* @theopavlove, https://github.com/lefttosolve2/open-math-agents/pull/237172

The three sets of definitions are isolated in separate namespaces. The final
theorems state the conclusions directly. None assumes an upstream solution.
-/

namespace PartialCode

def Goldbach : Prop :=
  ∀ N : ℕ, 4 ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N

/-- All codes permitted by the name, without choosing a Goldbach partition. -/
def Encodes (n m : ℕ) : Prop :=
  0 < n ∧ if n ≤ 2 then m = n else
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + n % 2 ∧ m = (1 + n % 2) * (p * q)

/-- Least valid code. Undefined inputs have no code. -/
noncomputable def A104772 (n : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ m, Encodes n m then some (Nat.find h) else none

/-- Decode an odd semiprime by its two prime factors, allowing a square. -/
def A104774 (m : ℕ) : ℕ :=
  if m ≤ 4 then if m = 3 then 0 else m
  else if 2 ∣ m then A104774 (m / 2) - 1
  else if (m / m.minFac).Prime then m.minFac + m / m.minFac else 0
termination_by m
decreasing_by omega

namespace GoldbachCode

lemma product (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (he : Even (p + q)) :
    A104774 (p * q) = p + q := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have h4 : 4 ≤ p * q := by nlinarith
  have hfac : (p * q).minFac.Prime := Nat.minFac_prime (by omega)
  have hm : (p * q).minFac = p ∨ (p * q).minFac = q := by
    rcases hfac.dvd_mul.mp (Nat.minFac_dvd _) with h | h
    · exact .inl ((hp.dvd_iff_eq hfac.ne_one).mp h).symm
    · exact .inr ((hq.dvd_iff_eq hfac.ne_one).mp h).symm
  rw [A104774]
  rcases hp.eq_two_or_odd with rfl | hpodd
  · have : q = 2 := by
      rw [Nat.even_iff] at he
      rcases hq.eq_two_or_odd with h | h <;> omega
    subst q
    norm_num
  rcases hq.eq_two_or_odd with rfl | hqodd
  · rw [Nat.even_iff] at he
    omega
  have hodd : ¬ 2 ∣ p * q := by
    rintro h
    rcases Nat.prime_two.dvd_mul.mp h with h | h <;> omega
  rw [if_neg (show ¬ p * q ≤ 4 by omega), if_neg hodd]
  rcases hm with h | h
  · rw [h, Nat.mul_div_cancel_left _ hp.pos, if_pos hq]
  · rw [h, Nat.mul_div_cancel _ hq.pos, if_pos hp, add_comm]

lemma correct (n m : ℕ) (h : Encodes n m) : A104774 m = n := by
  obtain ⟨hn, h⟩ := h
  split at h
  · subst m
    rw [A104774, if_pos (by omega), if_neg (by omega)]
  obtain ⟨p, q, hp, hq, he, rfl⟩ := h
  have hd := product p q hp hq (by rw [Nat.even_iff]; omega)
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · simpa [h0, he] using hd
  · have hp2 := hp.two_le
    have hq2 := hq.two_le
    rw [h1, show 1 + 1 = 2 by rfl, A104774,
      if_neg (show ¬ 2 * (p * q) ≤ 4 by nlinarith),
      if_pos (dvd_mul_right 2 _), Nat.mul_div_cancel_left _ (by decide : 0 < 2), hd]
    omega

lemma total : (∀ n : ℕ, 0 < n → ∃ m : ℕ, Encodes n m) ↔ Goldbach := by
  constructor
  · intro h n hn he
    obtain ⟨m, _, hm⟩ := h n (by omega)
    rw [if_neg (by omega : ¬ n ≤ 2)] at hm
    obtain ⟨p, q, hp, hq, hsum, _⟩ := hm
    exact ⟨p, q, hp, hq, by simpa [Nat.even_iff.mp he] using hsum⟩
  · intro h n hn
    by_cases h2 : n ≤ 2
    · exact ⟨n, hn, by simp [h2]⟩
    obtain ⟨p, q, hp, hq, he⟩ := h (n + n % 2) (by omega) (by rw [Nat.even_iff]; omega)
    exact ⟨_, hn, by rw [if_neg h2]; exact ⟨p, q, hp, hq, he, rfl⟩⟩

end GoldbachCode

open GoldbachCode in
theorem inversion :
    (∀ n m : ℕ, Encodes n m → A104774 m = n) ∧
    ((∀ n : ℕ, 0 < n → ∃ m : ℕ, Encodes n m) ↔ Goldbach) ∧
    (Goldbach → ∀ n : ℕ, 0 < n → (A104772 n).map A104774 = some n) := by
  refine ⟨correct, total, ?_⟩
  intro h n hn
  classical
  have hx := total.mpr h n hn
  unfold A104772
  rw [dif_pos hx, Option.map_some, correct _ _ (Nat.find_spec hx)]

end PartialCode

#print axioms PartialCode.inversion

namespace ConditionalCode

def goldbach : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

def evenEncoding (n : ℕ) : ℕ :=
  let p := ((List.range (n / 2 + 1)).find? fun p => decide (p.Prime ∧ (n - p).Prime)).getD 0
  p * (n - p)

def encode (n : ℕ) : ℕ :=
  if n ≤ 2 then n else if n % 2 = 0 then evenEncoding n else 2 * evenEncoding (n + 1)

def decode (n : ℕ) : ℕ :=
  if n = 3 then 0
  else if n ≤ 4 then n
  else if n % 2 = 0 then decode (n / 2) - 1
  else
    let p := n.minFac
    let q := n / p
    if p.Prime ∧ q.Prime then p + q else 0
termination_by n
decreasing_by omega

-- The inversion argument applies to every valid Goldbach pair.


namespace GoldbachCode

lemma product (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (he : Even (p + q)) :
    decode (p * q) = p + q := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have h4 : 4 ≤ p * q := by nlinarith
  have hfac : (p * q).minFac.Prime := Nat.minFac_prime (by omega)
  have hm : (p * q).minFac = p ∨ (p * q).minFac = q := by
    rcases hfac.dvd_mul.mp (Nat.minFac_dvd _) with h | h
    · exact .inl ((hp.dvd_iff_eq hfac.ne_one).mp h).symm
    · exact .inr ((hq.dvd_iff_eq hfac.ne_one).mp h).symm
  rw [decode, if_neg (by omega : p * q ≠ 3)]
  rcases hp.eq_two_or_odd with rfl | hpodd
  · have : q = 2 := by
      rw [Nat.even_iff] at he
      rcases hq.eq_two_or_odd with h | h <;> omega
    subst q
    norm_num
  rcases hq.eq_two_or_odd with rfl | hqodd
  · rw [Nat.even_iff] at he
    omega
  have hodd : ¬ (p * q) % 2 = 0 := by
    intro hd
    have h := Nat.dvd_of_mod_eq_zero hd
    rcases Nat.prime_two.dvd_mul.mp h with h | h <;> omega
  rw [if_neg (show ¬ p * q ≤ 4 by omega), if_neg hodd]
  dsimp only
  rcases hm with h | h
  · rw [h, Nat.mul_div_cancel_left _ hp.pos, if_pos (And.intro hp hq)]
  · rw [h, Nat.mul_div_cancel _ hq.pos, if_pos (And.intro hq hp), add_comm]

lemma even_case (h : goldbach) (n : ℕ) (hn : 4 ≤ n) (he : Even n) :
    decode (evenEncoding n) = n ∧ 4 ≤ evenEncoding n := by
  obtain ⟨p, q, hp, hq, hs⟩ := h n hn he
  let xs := List.range (n / 2 + 1)
  let good (k : ℕ) := decide (k.Prime ∧ (n - k).Prime)
  have existsPair : (xs.find? good).isSome := by
    apply List.find?_isSome.mpr
    rcases le_total p q with h | h
    · refine ⟨p, List.mem_range.mpr (by omega), ?_⟩
      simp [good, hp, show n - p = q by omega, hq]
    · refine ⟨q, List.mem_range.mpr (by omega), ?_⟩
      simp [good, hq, show n - q = p by omega, hp]
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp existsPair
  have encoded : evenEncoding n = k * (n - k) := by
    change (xs.find? good).getD 0 * (n - (xs.find? good).getD 0) = _
    rw [hk]
    rfl
  have hkn := List.mem_range.mp (List.mem_of_find?_eq_some hk)
  have hgood := List.find?_some hk
  simp only [good, decide_eq_true_eq] at hgood
  have sum : k + (n - k) = n := by omega
  rw [encoded]
  exact ⟨(product _ _ hgood.1 hgood.2 (sum.symm ▸ he)).trans sum,
    Nat.mul_le_mul hgood.1.two_le hgood.2.two_le⟩

end GoldbachCode

open GoldbachCode in
theorem inversion : ∀ (_ : goldbach) (n : ℕ), 0 < n → decode (encode n) = n := by
  intro h n hn
  unfold encode
  split
  · rw [decode, if_neg (by omega), if_pos (by omega)]
  split
  · exact (even_case h n (by omega) (by rw [Nat.even_iff]; omega)).1
  · obtain ⟨hd, h4⟩ := even_case h (n + 1) (by omega) (by rw [Nat.even_iff]; omega)
    rw [decode, if_neg (by omega), if_neg (by omega), if_pos (by omega),
      Nat.mul_div_cancel_left _ (by decide : 0 < 2), hd]
    omega

end ConditionalCode

#print axioms ConditionalCode.inversion

namespace ZeroCode

def goldbachPrimes (k : ℕ) : Finset ℕ :=
  (Finset.range (2 * k + 1)).filter (fun p => p.Prime ∧ (2 * k - p).Prime)


def goldbachLo (k : ℕ) : ℕ :=
  if h : (goldbachPrimes k).Nonempty then (goldbachPrimes k).min' h else 0


def goldbachHi (k : ℕ) : ℕ := 2 * k - goldbachLo k


def goldbachProduct (k : ℕ) : ℕ := goldbachLo k * goldbachHi k


def A104772 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n + 3 =>
      if (n + 3) % 2 = 0 then goldbachProduct ((n + 3) / 2)
      else 2 * goldbachProduct ((n + 4) / 2)


def semiprimeSum (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter
      (fun p => p.Prime ∧ (n / p).Prime ∧ p * (n / p) = n ∧ p ≤ n / p)).sum
    (fun p => p + n / p)


def A104774 (n : ℕ) : ℕ :=
  if n ≤ 4 then (if n = 3 then 0 else n)
  else if n % 2 = 0 then
    let u := A104774 (n / 2)
    u - (if u = 0 then 0 else 1)
  else semiprimeSum n
termination_by n
decreasing_by omega

-- Research supplement to PR #237172 by @theopavlove.
-- This version uses zero when there is no partition.

namespace GoldbachEquivalence

def Goldbach : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

lemma semiprime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    semiprimeSum (p * q) = p + q := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have onlyPair : ((Finset.range (p * q + 1)).filter
      (fun r => r.Prime ∧ (p * q / r).Prime ∧ r * (p * q / r) = p * q ∧
        r ≤ p * q / r)) = {p} := by
    ext r
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hr, _, eq, le⟩
      have hd : r ∣ p * q := ⟨_, eq.symm⟩
      rcases hr.dvd_mul.mp hd with h | h
      · exact ((hp.dvd_iff_eq hr.ne_one).mp h).symm
      have hqr := (hq.dvd_iff_eq hr.ne_one).mp h
      rw [← hqr, Nat.mul_div_cancel _ hq.pos] at le
      omega
    · rintro rfl
      rw [Nat.mul_div_cancel_left _ hp.pos]
      exact ⟨by nlinarith, hp, hq, rfl, hpq⟩
  rw [semiprimeSum, onlyPair, Finset.sum_singleton, Nat.mul_div_cancel_left _ hp.pos]

lemma product (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) (he : Even (p + q)) :
    A104774 (p * q) = p + q := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  rw [A104774]
  rcases hp.eq_two_or_odd with rfl | hpodd
  · have : q = 2 := by
      rw [Nat.even_iff] at he
      rcases hq.eq_two_or_odd with h | h <;> omega
    subst q
    norm_num
  rcases hq.eq_two_or_odd with rfl | hqodd
  · omega
  have odd : (p * q) % 2 ≠ 0 := by rw [Nat.mul_mod, hpodd, hqodd]; decide
  have h4 : 4 ≤ p * q := Nat.mul_le_mul hp2 hq2
  rw [if_neg (show ¬ p * q ≤ 4 by omega), if_neg odd, semiprime p q hp hq hpq]

lemma even_case (h : Goldbach) (k : ℕ) (hk : 2 ≤ k) :
    A104774 (goldbachProduct k) = 2 * k ∧ 4 ≤ goldbachProduct k := by
  obtain ⟨p, q, hp, hq, hs⟩ := h (2 * k) (by omega) (by rw [Nat.even_iff]; omega)
  have ex : (goldbachPrimes k).Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp,
      by rw [show 2 * k - p = q by omega]; exact hq⟩⟩
  let r := (goldbachPrimes k).min' ex
  have hr : r ∈ goldbachPrimes k := Finset.min'_mem _ _
  obtain ⟨hrk, hrp, hsp⟩ := Finset.mem_filter.mp hr
  have hrle := Finset.mem_range.mp hrk
  have hle : r ≤ 2 * k - r := by
    apply Finset.min'_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsp,
      by rw [show 2 * k - (2 * k - r) = r by omega]; exact hrp⟩
  have enc : goldbachProduct k = r * (2 * k - r) := by
    unfold goldbachProduct goldbachHi goldbachLo
    rw [dif_pos ex]
  rw [enc]
  exact ⟨(product _ _ hrp hsp hle (by rw [Nat.even_iff]; omega)).trans (by omega),
    Nat.mul_le_mul hrp.two_le hsp.two_le⟩

theorem equivalent : (∀ n : ℕ, 1 ≤ n → A104774 (A104772 n) = n) ↔ Goldbach := by
  constructor
  · intro h n hn he
    rw [Nat.even_iff] at he
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 3 := ⟨n - 3, by omega⟩
    let k := (t + 3) / 2
    have hh := h (t + 3) (by omega)
    rw [A104772, if_pos he] at hh
    have ex : (goldbachPrimes k).Nonempty := by
      by_contra hx
      have hz : goldbachProduct k = 0 := by
        rw [goldbachProduct, goldbachLo, dif_neg hx, zero_mul]
      rw [hz, A104774, if_pos (by decide), if_neg (by decide)] at hh
      omega
    obtain ⟨p, hp⟩ := ex
    obtain ⟨hp0, hp1, hp2⟩ := Finset.mem_filter.mp hp
    have := Finset.mem_range.mp hp0
    exact ⟨p, 2 * k - p, hp1, hp2, by omega⟩
  · intro h n hn
    rcases n with _ | _ | _ | t
    · omega
    · rw [A104772, A104774]; norm_num
    · rw [A104772, A104774]; norm_num
    rw [A104772]
    split
    · exact (even_case h ((t + 3) / 2) (by omega)).1.trans (by omega)
    · obtain ⟨hd, h4⟩ := even_case h ((t + 4) / 2) (by omega)
      rw [A104774, if_neg (by omega), if_pos (by omega),
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      simp only [hd]
      split <;> omega

end GoldbachEquivalence

end ZeroCode

#print axioms ZeroCode.GoldbachEquivalence.equivalent
