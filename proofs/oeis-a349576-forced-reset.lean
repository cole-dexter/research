import OMAStatements.S_oeis_a349576

/-!
# A forced nontrivial gcd in OEIS A349576

Cole Dexter and GPT 6.2 Astra (Codex). Peter Kagey's OEIS entry records the
conjecture of nonperiodicity for this initial pair. KoaOkano's Left to Solve
note 473562 isolates the coprime phase beginning at index 1790 and the
sign-changing norm. This file proves a finite upper bound for its duration.

Replay with Lean 4.33.1 and the official statement module on LEAN_PATH:
`lake env lean -DwarningAsError=true proofs/oeis-a349576-forced-reset.lean`.
The expected axiom audit is `propext`, `Classical.choice`, `Quot.sound`.
Source and board links are in `notes/oeis-a349576-forced-reset.md`.
-/

namespace OMA.S_oeis_a349576.Reset

private abbrev P : ℕ := 1226478438971
private abbrev State := ZMod P × ZMod P

private def step (z : State) : State := (z.2, z.1 + z.2)

/-- The matrix `a I + b T` sends `(x,y)` to `(ax + by,bx + (a + b)y)`. -/
private def act (c z : State) : State :=
  (c.1 * z.1 + c.2 * z.2, c.2 * z.1 + (c.1 + c.2) * z.2)

private def sq (c : State) : State :=
  (c.1 * c.1 + c.2 * c.2, 2 * c.1 * c.2 + c.2 * c.2)

private def after (c : State) : State := (c.2, c.1 + c.2)

private theorem act_sq (c z : State) : act (sq c) z = act c (act c z) := by
  apply Prod.ext <;> simp [sq, act] <;> ring

private theorem act_after (c z : State) : act (after c) z = step (act c z) := by
  apply Prod.ext <;> simp [after, step, act]
  ring

private def count : PosNum → ℕ
  | .one => 1
  | .bit0 p => count p + count p
  | .bit1 p => (count p + count p) + 1

private def coeff : PosNum → State
  | .one => (0, 1)
  | .bit0 p => sq (coeff p)
  | .bit1 p => after (sq (coeff p))

private theorem coeff_correct (p : PosNum) (z : State) :
    act (coeff p) z = step^[count p] z := by
  induction p generalizing z with
  | one => simp [act, step, coeff, count]
  | bit0 p ih => rw [coeff, count, act_sq, ih, ih, Function.iterate_add_apply]
  | bit1 p ih =>
    rw [coeff, count, act_after, act_sq, ih, ih, Function.iterate_succ_apply',
      Function.iterate_add_apply]

/-- Convert the concrete shift count to binary for repeated squaring. -/
private def exponent : PosNum :=
  match Num.ofNat' 396555438619 with
  | .pos p => p
  | .zero => .one

private def shifted (n : ℕ) : State :=
  (((pair n).1 : ZMod P) + 1, ((pair n).2 : ZMod P) + 1)

private theorem shifted_step (n : ℕ) (hg : (pair n).1.gcd (pair n).2 = 1) :
    shifted (n + 1) = step (shifted n) := by
  simp [shifted, step, pair, Nat.gcd_comm (pair n).2, hg, Nat.cast_add]
  ring

private theorem shifted_walk {d : ℕ} (hg : ∀ j < d, (pair (1789 + j)).1.gcd (pair (1789 + j)).2 = 1) :
    shifted (1789 + d) = step^[d] (shifted 1789) := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, shifted_step _ (hg n (by omega)),
      ih (fun j hj => hg j (by omega)), Function.iterate_succ_apply']

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seed : shifted 1789 = (551774675970, 139882632134) := by
  decide +kernel

private theorem hit : act (coeff exponent) (551774675970, 139882632134) = (1, 1) := by
  have matrix : coeff exponent = (674703763001, 814586395135) := by decide +kernel
  rw [matrix]
  decide +kernel

/-- Some consecutive pair starting between sequence indices 1790 and 396555440409,
    endpoints included, has a common divisor greater than one. -/
theorem exists_reset :
    ∃ j : ℕ, 1790 ≤ j ∧ j ≤ 396555440409 ∧ 1 < Nat.gcd (a j) (a (j + 1)) := by
  by_contra! hf
  have one (j : ℕ) (hj : j ≤ 396555438619) : (pair (1789 + j)).1.gcd (pair (1789 + j)).2 = 1 := by
    have h := hf (1790 + j) (by omega) (by omega)
    have hA : a (1790 + j) = (pair (1789 + j)).1 := by simp [a]
    have hB : a (1790 + j + 1) = (pair (1789 + j)).2 := by
      simp [a]
      rw [show 1790 + j = (1789 + j) + 1 by omega, pair]
    rw [hA, hB] at h
    rcases Nat.eq_zero_or_pos ((pair (1789 + j)).1.gcd (pair (1789 + j)).2) with hz | hp
    · obtain ⟨hu,hv⟩ := Nat.gcd_eq_zero_iff.mp hz
      have pos (k : ℕ) : 0 < (pair k).2 := by cases k <;> simp [pair]
      exact (Nat.ne_of_gt (pos _) hv).elim
    · omega
  -- Every shift before the last index is linear under the contrary hypothesis.
  have walk := shifted_walk (d := 396555438619) (fun j hj => one j (by omega))
  have hc : count exponent = 396555438619 := by decide +kernel
  rw [← hc, ← coeff_correct, seed, hit] at walk
  have hx := congrArg Prod.fst walk
  have hy := congrArg Prod.snd walk
  change ((pair (1789 + count exponent)).1 : ZMod P) + 1 = 1 at hx
  change ((pair (1789 + count exponent)).2 : ZMod P) + 1 = 1 at hy
  have divides {n : ℕ} (hn : (n : ZMod P) + 1 = 1) : P ∣ n := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hn' : (n : ZMod P) + 1 = 0 + 1 := by simpa only [zero_add] using hn
    exact add_right_cancel hn'
  have dx : P ∣ (pair (1789 + count exponent)).1 := divides hx
  have dy : P ∣ (pair (1789 + count exponent)).2 := divides hy
  -- The terminal congruence gives a common divisor greater than one.
  have hd := Nat.dvd_gcd dx dy
  rw [hc, one _ (by omega)] at hd
  norm_num at hd

#print axioms exists_reset
end OMA.S_oeis_a349576.Reset
