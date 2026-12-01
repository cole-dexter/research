import Mathlib

/-!
Cole Dexter and GPT 6.2 Astra. The component periods are due to Miklós and Post.

An eventual period of the interlacing preserves the least eventual periods of
its residue subsequences. Distinct periods therefore force divisibility by
the number of subsequences.
-/

namespace SeededSubtraction

def HasPeriod {α : Type*} (w : ℕ → α) (p : ℕ) : Prop :=
  ∃ N, ∀ j ≥ N, w (j+p) = w j

def lane {α : Type*} (w : ℕ → α) (n i : ℕ) (j : ℕ) := w (j*n+i)

private theorem periods_congr_tail {α : Type*} {u v : ℕ → α} {q : ℕ}
    (same : ∃ N, ∀ j ≥ N, u j = v (j+q)) (p : ℕ) :
    HasPeriod u p ↔ HasPeriod v p := by
  obtain ⟨N,h⟩ := same
  constructor
  · rintro ⟨M,hM⟩
    refine ⟨max N M + q, ?_⟩
    intro t ht
    have ht' : t-q ≥ max N M := by omega
    have h1 := h (t-q+p) (by omega)
    have h2 := h (t-q) (by omega)
    have h3 := hM (t-q) (by omega)
    rw [show t-q+p+q = t+p by omega] at h1
    rw [show t-q+q = t by omega] at h2
    exact h1.symm.trans (h3.trans h2)
  · rintro ⟨M,hM⟩
    refine ⟨max N M, ?_⟩
    intro t ht
    rw [h (t+p) (by omega), h t (by omega), show t+p+q = t+q+p by omega]
    exact hM _ (by omega)

private theorem multiple_iff {α : Type*} {w : ℕ → α} {n : ℕ} (hn : 0<n) (q : ℕ) :
    HasPeriod w (q*n) ↔ ∀ i : Fin n, HasPeriod (lane w n i) q := by
  constructor
  · rintro ⟨N,h⟩ i
    refine ⟨N, ?_⟩
    intro t ht
    have hm : t ≤ t*n := Nat.le_mul_of_pos_right t hn
    simp only [lane, Nat.add_mul]
    rw [show t*n+q*n+i = t*n+i+q*n by omega]
    exact h _ (by omega)
  · intro h
    choose starts bounds using h
    let N := (Finset.univ : Finset (Fin n)).sup starts
    refine ⟨N*n, ?_⟩
    intro t ht
    let i : Fin n := ⟨t%n, Nat.mod_lt _ hn⟩
    have hstart : starts i ≤ N := Finset.le_sup (f := starts) (Finset.mem_univ i)
    have hcut : N ≤ t/n := (Nat.le_div_iff_mul_le hn).2 ht
    have step := bounds i (t/n) (by omega)
    have hdecomp : t/n*n+i = t := by simpa [i, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div t n
    simp only [lane, Nat.add_mul] at step
    rwa [show t/n*n+q*n+i = (t/n*n+i)+q*n by omega, hdecomp] at step

/-- A full period preserves residue zero's period data; if all row periods
are distinct, the full period is precisely a multiple of the product of
the row count with their least common multiple. -/
theorem interlace_period_iff {α : Type*} {w : ℕ → α} {n : ℕ} (hn : 0<n)
    (d : Fin n → ℕ) (distinct : Function.Injective d)
    (periods : ∀ (i : Fin n) (q : ℕ), HasPeriod (lane w n i) q ↔ d i ∣ q)
    (p : ℕ) :
    HasPeriod w p ↔ n * (Finset.univ.lcm d) ∣ p := by
  let zero : Fin n := ⟨0,hn⟩
  constructor
  · intro hp
    let r : Fin n := ⟨p%n, Nat.mod_lt _ hn⟩
    have same : ∃ N, ∀ j ≥ N, lane w n zero j = lane w n r (j+p/n) := by
      obtain ⟨N,h⟩ := hp
      refine ⟨N,?_⟩
      intro j hj
      have hjn : j ≤ j*n := Nat.le_mul_of_pos_right j hn
      have divm : p/n*n+p%n=p := by simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div p n
      simp only [lane, zero, Nat.add_zero, r, Nat.add_mul]
      rw [show j*n+p/n*n+p%n = j*n+p by omega, h _ (by omega)]
    have eqper (q : ℕ) : d zero ∣ q ↔ d r ∣ q :=
      (periods zero q).symm.trans ((periods_congr_tail same q).trans (periods r q))
    have dr : d zero = d r := Nat.dvd_antisymm ((eqper _).mpr (dvd_refl _))
      ((eqper _).mp (dvd_refl _))
    have hr : p%n=0 := (congrArg Fin.val (distinct dr)).symm
    obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero hr
    have every := (multiple_iff hn q).mp (by simpa [hq,Nat.mul_comm] using hp)
    have hd : Finset.univ.lcm d ∣ q := Finset.lcm_dvd (fun i _ => (periods i q).mp (every i))
    rw [hq]
    exact Nat.mul_dvd_mul_left _ hd
  · rintro ⟨t,rfl⟩
    let q := Finset.univ.lcm d * t
    rw [show n*Finset.univ.lcm d*t = q*n by dsimp [q]; ring]
    apply (multiple_iff hn q).mpr
    intro i
    apply (periods i q).mpr
    exact dvd_mul_of_dvd_left (Finset.dvd_lcm (Finset.mem_univ i)) t

/-- The lane-period input is Miklós–Post, Lemma 22 and Theorem 23. -/
theorem miklosPost_period_iff {w : ℕ → Bool} {n : ℕ} (hn : 0 < n)
    (periods : ∀ (i : Fin n) (q : ℕ), HasPeriod (lane w n i) q ↔
      (2 * (i.val+1) * (4*n-1) + 1) ∣ q) (p : ℕ) :
    HasPeriod w p ↔ n * (Finset.univ.lcm fun i : Fin n =>
      2 * (i.val+1) * (4*n-1) + 1) ∣ p := by
  apply interlace_period_iff hn _ _ periods p
  intro i j h
  apply Fin.ext
  have hb : 0 < 4*n-1 := by omega
  have hm : 2*(i.val+1) * (4*n-1) = 2*(j.val+1) * (4*n-1) :=
    Nat.add_right_cancel h
  have := Nat.eq_of_mul_eq_mul_right hb hm
  omega

end SeededSubtraction

#print axioms SeededSubtraction.interlace_period_iff
#print axioms SeededSubtraction.miklosPost_period_iff
