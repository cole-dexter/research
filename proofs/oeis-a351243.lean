import OMAStatements.S_oeis_a351243

/-!
A disproof: 247 is not a quotient of two terms of A147991 (the first counterexample listed in
A351243). Terms of A147991 are the numbers whose balanced ternary digits are all nonzero, built
from the top digit. Writing b = 247 * a and peeling one digit of a at a time, the carry stays in
the finite set `C` below, and no carry in `C` yields a term at the top digit a = 1.
-/

namespace OMA.A351243Proof

open OMA.S_oeis_a351243

theorem S_pos {n : ℕ} (h : S n) : 1 ≤ n := by
  induction h with
  | one => exact le_rfl
  | minus x _ ih => omega
  | plus x _ ih => omega

theorem S_inv (n : ℕ) (h : S n) : n = 1 ∨ (∃ y, S y ∧ n = 3 * y - 1) ∨ (∃ y, S y ∧ n = 3 * y + 1) := by
  cases h with
  | one => exact Or.inl rfl
  | minus x hx => exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
  | plus x hx => exact Or.inr (Or.inr ⟨x, hx, rfl⟩)

theorem S_not_three (n : ℕ) (h : S n) : n % 3 ≠ 0 := by
  rcases S_inv n h with rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · norm_num
  · have := S_pos hy; omega
  · omega

theorem S_inv1 (y : ℕ) (h : S (3 * y + 1)) : y = 0 ∨ S y := by
  rcases S_inv _ h with h1 | ⟨z, hz, hz2⟩ | ⟨z, hz, hz2⟩
  · left; omega
  · have := S_pos hz; omega
  · right; have : y = z := by omega
    rw [this]; exact hz

theorem S_inv2 (y : ℕ) (h : S (3 * y + 2)) : S (y + 1) := by
  rcases S_inv _ h with h1 | ⟨z, hz, hz2⟩ | ⟨z, hz, hz2⟩
  · omega
  · have : y + 1 = z := by have := S_pos hz; omega
    rw [this]; exact hz
  · omega

/-- Decision procedure for membership (with fuel). -/
def inSF : ℕ → ℕ → Bool
  | 0, n => n == 1
  | f + 1, n =>
    if n ≤ 1 then n == 1
    else if n % 3 = 0 then false
    else if n % 3 = 1 then inSF f (n / 3) else inSF f (n / 3 + 1)

theorem inSF_sound (f : ℕ) : ∀ n, n ≤ f → S n → inSF f n = true := by
  induction f with
  | zero => intro n hn h; have := S_pos h; omega
  | succ f ih =>
    intro n hn h
    have h1 := S_pos h
    have h3 := S_not_three n h
    unfold inSF
    by_cases hle : n ≤ 1
    · rw [if_pos hle]; simp; omega
    · rw [if_neg hle, if_neg h3]
      by_cases hm : n % 3 = 1
      · rw [if_pos hm]
        have e : n = 3 * (n / 3) + 1 := by omega
        rw [e] at h
        rcases S_inv1 _ h with h0 | h'
        · omega
        · exact ih _ (by omega) h'
      · rw [if_neg hm]
        have e : n = 3 * (n / 3) + 2 := by omega
        rw [e] at h
        exact ih _ (by omega) (S_inv2 _ h)

/-- The reachable carries. -/
def C : List ℤ := [(-116), (-110), (-104), (-102), (-98), (-82), (-68), (-66), (-62), (-60), (-50), (-48), (-46), (-44), 0, 44, 46, 48, 50, 60, 62, 66, 68, 82, 98, 102, 104, 110, 116]

theorem base_check : ∀ c ∈ C, inSF 400 (247 + c).toNat = false := by decide

theorem C_bound : ∀ c ∈ C, -116 ≤ c ∧ c ≤ 116 := by decide

theorem closure : ∀ c ∈ C, ∀ d ∈ ([-1, 1] : List ℤ),
    (247 * d + c) % 3 = 0 ∨ ((247 * d + c) % 3 = 1 ∧ (247 * d + c - 1) / 3 ∈ C) ∨
      ((247 * d + c) % 3 = 2 ∧ (247 * d + c + 1) / 3 ∈ C) := by decide

theorem key : ∀ x, S x → ∀ c ∈ C, ∀ n : ℕ, (n : ℤ) = 247 * (x : ℤ) + c → ¬ S n := by
  intro x hx
  induction hx with
  | one =>
    intro c hc n hn hS
    have hb := base_check c hc
    have hcb := C_bound c hc
    have hn' : (247 + c).toNat = n := by omega
    rw [hn'] at hb
    have := inSF_sound 400 n (by omega) hS
    rw [hb] at this
    exact Bool.false_ne_true this
  | minus x hx ih =>
    intro c hc n hn hS
    have hx1 := S_pos hx
    have hcast : ((3 * x - 1 : ℕ) : ℤ) = 3 * (x : ℤ) - 1 := by omega
    rw [hcast] at hn
    have hcb := C_bound c hc
    rcases closure c hc (-1) (by simp) with h0 | ⟨h1, hc'⟩ | ⟨h2, hc'⟩
    · exact S_not_three n hS (by omega)
    · have e : n = 3 * (n / 3) + 1 := by omega
      rw [e] at hS
      rcases S_inv1 _ hS with h00 | h'
      · omega
      · exact ih _ hc' (n / 3) (by omega) h'
    · have e : n = 3 * (n / 3) + 2 := by omega
      rw [e] at hS
      exact ih _ hc' (n / 3 + 1) (by omega) (S_inv2 _ hS)
  | plus x hx ih =>
    intro c hc n hn hS
    have hx1 := S_pos hx
    push_cast at hn
    have hcb := C_bound c hc
    rcases closure c hc 1 (by simp) with h0 | ⟨h1, hc'⟩ | ⟨h2, hc'⟩
    · exact S_not_three n hS (by omega)
    · have e : n = 3 * (n / 3) + 1 := by omega
      rw [e] at hS
      rcases S_inv1 _ hS with h00 | h'
      · omega
      · exact ih _ hc' (n / 3) (by omega) h'
    · have e : n = 3 * (n / 3) + 2 := by omega
      rw [e] at hS
      exact ih _ hc' (n / 3 + 1) (by omega) (S_inv2 _ hS)

end OMA.A351243Proof

open OMA.S_oeis_a351243 OMA.A351243Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a351243.main) := by
  intro h
  obtain ⟨a, b, ha, hb, rfl⟩ := h 247 (by norm_num) (by norm_num)
  exact key a ha 0 (by decide) (247 * a) (by push_cast; ring) hb
