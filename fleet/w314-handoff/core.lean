namespace OMA.VdW314

def andShift (B d : Nat) : Nat → Nat
  | 0 => B
  | k+1 => andShift B d k &&& (B >>> ((k+1)*d))

theorem andShift_testBit (B d : Nat) : ∀ (k i : Nat),
    (andShift B d k).testBit i = true ↔ ∀ t ≤ k, B.testBit (i + t*d) = true := by
  intro k
  induction k with
  | zero => intro i; simp [andShift]
  | succ k ih =>
    intro i
    simp only [andShift, Nat.testBit_and, Bool.and_eq_true, ih, Nat.testBit_shiftRight]
    constructor
    · rintro ⟨h1, h2⟩ t ht
      rcases Nat.lt_or_ge t (k+1) with h | h
      · exact h1 t (by omega)
      · have : t = k+1 := by omega
        subst this
        rw [Nat.add_comm]; exact h2
    · intro h
      exact ⟨fun t ht => h t (by omega), by rw [Nat.add_comm]; exact h (k+1) (le_refl _)⟩

def go (N : Nat) : Nat → Nat → Nat → Nat → List Nat → Option (Nat × List Nat)
  | 0, _, _, _, _ => none
  | f+1, R, B, w, rest =>
    if w ≤ 1 then
      match rest with
      | [] => none
      | x :: xs => go N f R B x xs
    else
      let v := w &&& 511
      let w' := w >>> 9
      if v < N then
        match go N f (R ||| 2^v) B w' rest with
        | none => none
        | some (w2, rest2) => go N f R (B ||| 2^v) w2 rest2
      else if v < N + 100 then
        if 0 < v - N ∧ andShift R (v-N) 2 ≠ 0 then some (w', rest) else none
      else
        if 0 < v - (N+100) ∧ andShift B (v-(N+100)) 13 ≠ 0 then some (w', rest) else none

def Compat (N : Nat) (c : Nat → Bool) (R B : Nat) : Prop :=
  (∀ i, R.testBit i = true → i < N ∧ c i = true) ∧
  (∀ i, B.testBit i = true → i < N ∧ c i = false)

def Valid (N : Nat) (c : Nat → Bool) : Prop :=
  (∀ a d, 0 < d → a + 2*d < N → ¬ (∀ t ≤ 2, c (a + t*d) = true)) ∧
  (∀ a d, 0 < d → a + 13*d < N → ¬ (∀ t ≤ 13, c (a + t*d) = false))

theorem compat_add_red {N : Nat} {c : Nat → Bool} {R B v : Nat} (h : Compat N c R B)
    (hv : v < N) (hc : c v = true) : Compat N c (R ||| 2^v) B := by
  refine ⟨fun i hi => ?_, h.2⟩
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hi
  rcases hi with hi | hi
  · exact h.1 i hi
  · have : v = i := by simpa using hi
    subst this; exact ⟨hv, hc⟩

theorem compat_add_blue {N : Nat} {c : Nat → Bool} {R B v : Nat} (h : Compat N c R B)
    (hv : v < N) (hc : c v = false) : Compat N c R (B ||| 2^v) := by
  refine ⟨h.1, fun i hi => ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hi
  rcases hi with hi | hi
  · exact h.2 i hi
  · have : v = i := by simpa using hi
    subst this; exact ⟨hv, hc⟩

theorem go_sound (N : Nat) (c : Nat → Bool) (hV : Valid N c) :
    ∀ (f R B w : Nat) (rest : List Nat) (out : Nat × List Nat),
      go N f R B w rest = some out → Compat N c R B → False := by
  intro f
  induction f with
  | zero => intro R B w rest out h; simp [go] at h
  | succ f ih =>
    intro R B w rest out h hC
    unfold go at h
    by_cases h1 : w ≤ 1
    · simp only [h1, ↓reduceIte] at h
      cases rest with
      | nil => simp at h
      | cons x xs => exact ih R B x xs out h hC
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : w &&& 511 < N
      · simp only [h2, ↓reduceIte] at h
        cases hgo : go N f (R ||| 2^(w &&& 511)) B (w >>> 9) rest with
        | none => rw [hgo] at h; simp at h
        | some o =>
          obtain ⟨w2, r2⟩ := o
          rw [hgo] at h
          cases hcv : c (w &&& 511) with
          | true => exact ih _ _ _ _ _ hgo (compat_add_red hC h2 hcv)
          | false => exact ih _ _ _ _ out h (compat_add_blue hC h2 hcv)
      · simp only [h2, ↓reduceIte] at h
        by_cases h3 : w &&& 511 < N + 100
        · simp only [h3, ↓reduceIte] at h
          by_cases h4 : 0 < (w &&& 511) - N ∧ andShift R ((w &&& 511) - N) 2 ≠ 0
          · obtain ⟨hd, hne⟩ := h4
            obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
            rw [andShift_testBit] at hi
            refine hV.1 i ((w &&& 511) - N) hd ?_ (fun t ht => (hC.1 _ (hi t ht)).2)
            exact (hC.1 _ (hi 2 (le_refl _))).1
          · rw [if_neg h4] at h; simp at h
        · simp only [h3, ↓reduceIte] at h
          by_cases h5 : 0 < (w &&& 511) - (N+100) ∧ andShift B ((w &&& 511) - (N+100)) 13 ≠ 0
          · obtain ⟨hd, hne⟩ := h5
            obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
            rw [andShift_testBit] at hi
            refine hV.2 i ((w &&& 511) - (N+100)) hd ?_ (fun t ht => (hC.2 _ (hi t ht)).2)
            exact (hC.2 _ (hi 13 (le_refl _))).1
          · rw [if_neg h5] at h; simp at h

end OMA.VdW314
