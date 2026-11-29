import PackedCompaction

-- Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
namespace Displacement

private abbrev B : ℕ := 2^24
private abbrev H : ℕ := 2^23

/-- Little-endian positional evaluation of the first n digits. -/
private def packDigits : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + B * packDigits n (fun i => f (i+1))

private theorem pack_add (n : ℕ) (f g : ℕ → ℕ) :
    packDigits n f + packDigits n g = packDigits n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => simp [packDigits]
  | succ n ih =>
    simp only [packDigits, ← ih, Nat.mul_add]
    omega

private theorem pack_mul (n k : ℕ) (f : ℕ → ℕ) :
    k * packDigits n f = packDigits n (fun i => k * f i) := by
  induction n generalizing f with
  | zero => simp [packDigits]
  | succ n ih =>
    simp only [packDigits, ← ih]
    ring

private theorem pack_congr {n : ℕ} {f g : ℕ → ℕ} (he : ∀ i, i<n → f i = g i) :
    packDigits n f = packDigits n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [packDigits]
    rw [he 0 (by omega), ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1))
      (fun i hi => he _ (by omega))]

private theorem ones_pack (bits : ℕ) :
    ones bits = packDigits (2^bits) (fun _ => 1) := by
  have geom (n : ℕ) : (B-1)*packDigits n (fun _ => 1) + 1 = B^n := by
    induction n with
    | zero => simp [packDigits]
    | succ n ih =>
      rw [Nat.pow_succ, ← ih]
      simp only [packDigits]
      change 16777215*(1+16777216*_)+1 = (16777215*_+1)*16777216
      omega
  have he := geom (2^bits)
  have hs : B^(2^bits) - 1 = (B-1)*packDigits (2^bits) (fun _ => 1) := by omega
  unfold ones
  rw [Nat.one_shiftLeft]
  change (2^(24*2^bits)-1)/(B-1) = _
  rw [Nat.pow_mul, hs, Nat.mul_div_cancel_left _ (by decide)]

private theorem and_split (a b c d : ℕ) (ha : a<B) (hc : c<B) :
    (a+B*b) &&& (c+B*d) = (a &&& c) + B*(b &&& d) := by
  have h := Nat.mod_add_div ((a+B*b) &&& (c+B*d)) B
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow,
    Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc,
    Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hc, Nat.zero_add, Nat.zero_add] at h
  exact h.symm

private theorem pack_and (n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i, i<n → f i<B)
    (hg : ∀ i, i<n → g i<B) :
    packDigits n f &&& packDigits n g = packDigits n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [packDigits]
  | succ n ih =>
    simp only [packDigits]
    rw [and_split _ _ _ _ (hf 0 (by omega)) (hg 0 (by omega)),
      ih (fun i => f (i+1)) (fun i => g (i+1))
        (fun i hi => hf _ (by omega)) (fun i hi => hg _ (by omega))]

private def flagDigit (c d : ℕ) := if c ≤ d then 1 else 0
private def reduceDigit (c d : ℕ) := if c ≤ d then d-c else d

private theorem flag_bit (c d : ℕ) (hc : c≤H) (hd : d<H) :
    (d+(H-c)) &&& H = H*flagDigit c d := by
  change c ≤ 8388608 at hc
  change d < 8388608 at hd
  by_cases h : c ≤ d
  · have top := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (i:=23) (n:=d+(H-c))
      (by change 8388608 ≤ d+(8388608-c); omega) (by change d+(8388608-c)<16777216; omega)
    simp only [flagDigit, if_pos h, Nat.mul_one]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and,Nat.testBit_two_pow]
    by_cases hj : 23=j
    · subst j
      simp [top]
    · simp [hj]
  · have top := Nat.testBit_lt_two_pow (i:=23) (x:=d+(H-c)) (by change d+(8388608-c)<8388608; omega)
    simp only [flagDigit, if_neg h, Nat.mul_zero]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and,Nat.testBit_two_pow]
    by_cases hj : 23=j
    · subst j
      simp [top]
    · simp [hj]

private theorem subtractIf_pack (n c : ℕ) (f : ℕ → ℕ) (hc : c≤H)
    (hf : ∀ i, i<n → f i<H) :
    subtractIf (packDigits n (fun _ => 1)) c (packDigits n f) =
      packDigits n (fun i => reduceDigit c (f i)) := by
  let flags := fun i => flagDigit c (f i)
  have he : (packDigits n f + (H-c)*packDigits n (fun _ => 1)) &&&
      (packDigits n (fun _ => 1) <<< 23) = H*packDigits n flags := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm (packDigits n (fun _ => 1)) H,
      pack_mul, pack_mul, pack_add, pack_and, pack_mul]
    · apply pack_congr
      intro i hi
      simpa [flags] using flag_bit c (f i) hc (hf i hi)
    · intro i hi
      simp only [Nat.mul_one]
      have hfi : f i < 8388608 := hf i hi
      change f i + (8388608-c) < 16777216
      omega
    · intro i _
      decide
  have split : packDigits n (fun i => reduceDigit c (f i)) + c*packDigits n flags =
      packDigits n f := by
    rw [pack_mul, pack_add]
    apply pack_congr
    intro i _
    by_cases h : c ≤ f i <;> simp [flags, reduceDigit, flagDigit, h]
  change packDigits n f - c * (((packDigits n f + (H-c)*packDigits n (fun _ => 1)) &&&
      (packDigits n (fun _ => 1) <<< 23)) >>> 23) = _
  rw [he, Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ (by decide)]
  omega

private theorem lane_div (v i : ℕ) : lane24 v i = v / B^i % B := by
  rw [lane24, Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.pow_mul]

private theorem lane_tail (v i : ℕ) : lane24 (v/B) i = lane24 v (i+1) := by
  rw [lane_div,lane_div,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm B]

private theorem repack (n v : ℕ) (hv : v < B^n) : packDigits n (lane24 v) = v := by
  induction n generalizing v with
  | zero => simp only [Nat.pow_zero, Nat.lt_one_iff] at hv; exact hv.symm
  | succ n ih =>
    have ht : v / B < B^n :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.pow_succ] using hv)
    have tail : (fun j => lane24 v (j+1)) = lane24 (v/B) := funext (fun j => (lane_tail v j).symm)
    rw [packDigits,tail,ih _ ht,lane_div,Nat.pow_zero,Nat.div_one,Nat.mod_add_div]

private theorem lane_pack (n : ℕ) (f : ℕ → ℕ) (hf : ∀ j, j<n → f j < B)
    (i : ℕ) (hi : i<n) : lane24 (packDigits n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have h0 := hf 0 (by omega)
    cases i with
    | zero =>
      rw [lane_div, Nat.pow_zero,Nat.div_one,packDigits,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [← lane_tail,packDigits,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt h0,Nat.zero_add]
      exact ih (fun j => f (j+1)) (fun j hj => hf _ (by omega)) i (by omega)

private theorem reduce_le (c d : ℕ) : reduceDigit c d ≤ d := by
  simp only [reduceDigit]
  split <;> omega

private theorem scalar_mod (d : ℕ) (hd : d < 16*prime) :
    reduceDigit (1*prime) (reduceDigit (2*prime) (reduceDigit (4*prime) (reduceDigit (8*prime) d))) =
      d % prime := by
  have half (c w : ℕ) (h : w < 2*c) : reduceDigit c w < c := by
    unfold reduceDigit
    split <;> omega
  have preserve (m w : ℕ) : reduceDigit (m*prime) w % prime = w % prime := by
    unfold reduceDigit
    split
    next hs =>
      have he := Nat.sub_add_cancel hs
      conv_rhs => rw [← he, Nat.add_mul_mod_self_right]
    next => rfl
  have h8 := half (8*prime) d (by simpa [← Nat.mul_assoc] using hd)
  have h4 := half (4*prime) _ (by simpa [← Nat.mul_assoc] using h8)
  have h2 := half (2*prime) _ (by simpa [← Nat.mul_assoc] using h4)
  have h1 := half (1*prime) _ (by simpa [← Nat.mul_assoc] using h2)
  have hv : _ < prime := h1
  rw [← Nat.mod_eq_of_lt hv, preserve,preserve,preserve,preserve]

private theorem reduce_packed (n : ℕ) (f : ℕ → ℕ) (hd : ∀ j, j<n → f j < 16*prime) :
    [8,4,2,1].foldl (fun z m => subtractIf (packDigits n (fun _ => 1)) (m*prime) z)
      (packDigits n f) = packDigits n (fun j => f j % prime) := by
  let f8 := fun j => reduceDigit (8*prime) (f j)
  let f4 := fun j => reduceDigit (4*prime) (f8 j)
  let f2 := fun j => reduceDigit (2*prime) (f4 j)
  have h0 (j) (hj : j<n) : f j < H := (hd j hj).trans_le (by decide)
  have h8 (j) (hj : j<n) : f8 j < H := lt_of_le_of_lt (reduce_le ..) (h0 j hj)
  have h4 (j) (hj : j<n) : f4 j < H := lt_of_le_of_lt (reduce_le ..) (h8 j hj)
  have h2 (j) (hj : j<n) : f2 j < H := lt_of_le_of_lt (reduce_le ..) (h4 j hj)
  simp only [List.foldl_cons,List.foldl_nil]
  rw [subtractIf_pack n (8*prime) f (by decide) h0,
    subtractIf_pack n (4*prime) f8 (by decide) h8,
    subtractIf_pack n (2*prime) f4 (by decide) h4,
    subtractIf_pack n (1*prime) f2 (by decide) h2]
  exact pack_congr (fun j hj => scalar_mod _ (hd j hj))

private theorem reduce_lanes (bits x : ℕ) (hx : x < B^(2^bits))
    (hd : ∀ i, i<2^bits → lane24 x i < 16*prime) (i : ℕ) (hi : i<2^bits) :
    lane24 ([8,4,2,1].foldl (fun z m => subtractIf (ones bits) (m*prime) z) x) i =
      lane24 x i % prime := by
  have hpack := reduce_packed (2^bits) (lane24 x) hd
  rw [repack (2^bits) x hx,← ones_pack] at hpack
  rw [hpack]
  exact lane_pack _ _ (fun _ _ => (Nat.mod_lt _ (by decide : 0<prime)).trans_le (by decide)) i hi

set_option exponentiation.threshold 450000 in
/-- The four conditional subtractions in the width-seven checker reduce each
24-bit lane modulo 65521 whenever that lane initially holds less than 16 times
the modulus. -/
theorem reduce_lanes_k7 (x : ℕ) (hx : x < 2^(24*16384))
    (hd : ∀ i, i<16384 → lane24 x i < 16*prime) (i : ℕ) (hi : i<16384) :
    lane24 ([8,4,2,1].foldl (fun z m => subtractIf (ones 14) (m*prime) z) x) i =
      lane24 x i % prime := by
  rw [Nat.pow_mul] at hx
  exact reduce_lanes 14 x hx hd i hi

/-- The four reductions preserve the total 16384-lane width. -/
theorem reduce_lanes_k7_size (x : ℕ) (hx : x < 2^(24*16384)) :
    [8,4,2,1].foldl (fun z m => subtractIf (ones 14) (m*prime) z) x < 2^(24*16384) := by
  have hl (units : ℕ) (ms : List ℕ) (v : ℕ) :
      ms.foldl (fun z m => subtractIf units (m*prime) z) v ≤ v := by
    induction ms generalizing v with
    | nil => exact Nat.le_refl _
    | cons m ms ih =>
      exact (ih (subtractIf units (m*prime) v)).trans (Nat.sub_le ..)
  exact (hl (ones 14) [8,4,2,1] x).trans_lt hx

end Displacement
