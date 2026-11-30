import OMAStatements.S_oeis_a274397
import Mathlib

/-! Disproof: the density of m with 5 dividing sigma(m) is 1, not 1/2. -/

namespace OMA.Aux_a274397
open ArithmeticFunction Filter Topology

noncomputable def f4 (n : ℕ) : ℝ := if n.Prime ∧ n % 5 = 4 then (1 : ℝ) / n else 0

theorem f4_nonneg (n : ℕ) : 0 ≤ f4 n := by
  unfold f4; split_ifs <;> positivity

theorem not_summable_f4 : ¬ Summable f4 := by
  intro hf
  have ha : IsUnit (4 : ZMod 5) := by decide
  obtain ⟨C, hC⟩ := ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound ha
  -- tail small
  have htail : ∃ Y : ℕ, ∑' n, (if Y ≤ n then f4 n else 0) < 1 / 8 := by
    have ht := hf.hasSum.tendsto_sum_nat
    have hev : ∀ᶠ Y in atTop, ∑' n, f4 n - ∑ i ∈ Finset.range Y, f4 i < 1 / 8 := by
      have : Tendsto (fun Y => ∑' n, f4 n - ∑ i ∈ Finset.range Y, f4 i) atTop (𝓝 0) := by
        have := ht.const_sub (∑' n, f4 n)
        simpa using this
      exact this.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨Y, hY⟩ := hev.exists
    refine ⟨Y, ?_⟩
    have hsplit : ∀ n, f4 n = (if n < Y then f4 n else 0) + (if Y ≤ n then f4 n else 0) := by
      intro n; by_cases h : n < Y
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mp h]
    have hs2 : Summable (fun n => if Y ≤ n then f4 n else 0) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs; exacts [f4_nonneg n, le_rfl])
        (fun n => by split_ifs; exacts [le_rfl, f4_nonneg n]) hf
    have hfin : ∑' n, (if n < Y then f4 n else 0) = ∑ i ∈ Finset.range Y, f4 i := by
      rw [tsum_eq_sum (s := Finset.range Y)]
      · apply Finset.sum_congr rfl; intro i hi; simp [Finset.mem_range.mp hi]
      · intro b hb; simp [Finset.mem_range.not.mp hb]
    have hs1 : Summable (fun n => if n < Y then f4 n else 0) := by
      apply summable_of_ne_finset_zero (s := Finset.range Y)
      intro b hb; simp [Finset.mem_range.not.mp hb]
    have : ∑' n, f4 n = ∑ i ∈ Finset.range Y, f4 i + ∑' n, (if Y ≤ n then f4 n else 0) := by
      rw [← hfin, ← Summable.tsum_add hs1 hs2]
      exact tsum_congr hsplit
    linarith
  obtain ⟨Y, hY⟩ := htail
  set T := ∑' n, (if Y ≤ n then f4 n else 0) with hT
  have hs2 : Summable (fun n => if Y ≤ n then f4 n else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs; exacts [f4_nonneg n, le_rfl])
      (fun n => by split_ifs; exacts [le_rfl, f4_nonneg n]) hf
  set B := ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt.residueClass (4 : ZMod 5) n) / n
  have hB := vonMangoldt.summable_residueClass_non_primes_div (4 : ZMod 5)
  set D := ∑ i ∈ Finset.range Y, Real.log i
  have hD : Summable (fun n : ℕ => if n < Y then Real.log n else 0) := by
    apply summable_of_ne_finset_zero (s := Finset.range Y)
    intro b hb; simp [Finset.mem_range.not.mp hb]
  have hDeq : ∑' n : ℕ, (if n < Y then Real.log n else 0) = D := by
    rw [tsum_eq_sum (s := Finset.range Y)]
    · apply Finset.sum_congr rfl; intro i hi; simp [Finset.mem_range.mp hi]
    · intro b hb; simp [Finset.mem_range.not.mp hb]
  have key : ∀ x : ℝ, x ∈ Set.Ioc 1 2 → (1 / 4 : ℝ) / (x - 1) - C ≤ B + D + T / (x - 1) := by
    intro x hx
    have hx1 : 0 < x - 1 := by linarith [hx.1]
    have h1 := hC hx
    have htot : (Nat.totient 5 : ℝ)⁻¹ = 1 / 4 := by
      rw [show Nat.totient 5 = 4 by decide]; norm_num
    rw [htot] at h1
    -- pointwise bound
    have hpt : ∀ n : ℕ, vonMangoldt.residueClass (4 : ZMod 5) n / (n : ℝ) ^ x ≤
        (if n.Prime then 0 else vonMangoldt.residueClass (4 : ZMod 5) n) / n
          + (if n < Y then Real.log n else 0) + (if Y ≤ n then f4 n else 0) / (x - 1) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [f4]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hnx : (n : ℝ) ≤ (n : ℝ) ^ x := by
        conv_lhs => rw [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hn1 hx.1.le
      have hnpos : (0 : ℝ) < n := by linarith
      have hR0 := vonMangoldt.residueClass_nonneg (4 : ZMod 5) n
      have hc3 : 0 ≤ (if Y ≤ n then f4 n else 0) / (x - 1) := by
        apply div_nonneg _ hx1.le; split_ifs; exacts [f4_nonneg n, le_rfl]
      have hc2 : 0 ≤ (if n < Y then Real.log n else 0) := by
        split_ifs; exacts [Real.log_nonneg hn1, le_rfl]
      by_cases hp : n.Prime
      · simp only [hp, if_true, zero_div, zero_add]
        by_cases hm : (n : ZMod 5) = 4
        · have hR : vonMangoldt.residueClass (4 : ZMod 5) n = Real.log n := by
            simp [vonMangoldt.residueClass, hm, vonMangoldt_apply_prime hp]
          rw [hR]
          have hmod : n % 5 = 4 := by
            have := (ZMod.natCast_eq_natCast_iff' n 4 5).mp (by simpa using hm)
            simpa using this
          by_cases hy : n < Y
          · simp only [hy, if_true, not_le.mpr hy, if_false, zero_div, add_zero]
            rw [div_le_iff₀ (by positivity)]
            have : Real.log n * 1 ≤ Real.log n * (n : ℝ) ^ x :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.log_nonneg hn1)
            linarith
          · simp only [hy, if_false, not_lt.mp hy, if_true, zero_add]
            simp only [f4, hp, hmod, and_self, if_true]
            have hl := Real.log_le_rpow_div (le_of_lt hnpos) hx1
            have hpow : (n : ℝ) ^ x = (n : ℝ) ^ (x - 1) * n := by
              rw [← Real.rpow_add_one hnpos.ne']; ring_nf
            rw [hpow, div_le_div_iff₀ (by positivity) hx1]
            have hq : 0 < (n : ℝ) ^ (x - 1) := by positivity
            rw [le_div_iff₀ hx1] at hl
            calc Real.log n * (x - 1) ≤ (n : ℝ) ^ (x - 1) := hl
              _ = 1 / n * ((n : ℝ) ^ (x - 1) * n) := by field_simp
        · have hR : vonMangoldt.residueClass (4 : ZMod 5) n = 0 := by
            simp [vonMangoldt.residueClass, hm]
          rw [hR, zero_div]; linarith
      · simp only [hp, if_false]
        have : vonMangoldt.residueClass (4 : ZMod 5) n / (n : ℝ) ^ x ≤
            vonMangoldt.residueClass (4 : ZMod 5) n / n :=
          div_le_div_of_nonneg_left hR0 hnpos hnx
        linarith
    have hsumR : Summable (fun n : ℕ => (if n.Prime then 0 else vonMangoldt.residueClass (4 : ZMod 5) n) / n
          + (if n < Y then Real.log n else 0) + (if Y ≤ n then f4 n else 0) / (x - 1)) :=
      (hB.add hD).add (hs2.div_const _)
    have hle : ∑' n : ℕ, vonMangoldt.residueClass (4 : ZMod 5) n / (n : ℝ) ^ x ≤
        B + D + T / (x - 1) := by
      have hsl : Summable (fun n : ℕ => vonMangoldt.residueClass (4 : ZMod 5) n / (n : ℝ) ^ x) :=
        Summable.of_nonneg_of_le (fun n => div_nonneg (vonMangoldt.residueClass_nonneg _ n)
          (Real.rpow_nonneg (Nat.cast_nonneg n) x)) hpt hsumR
      calc _ ≤ _ := Summable.tsum_le_tsum hpt hsl hsumR
        _ = B + D + T / (x - 1) := by
          rw [Summable.tsum_add (hB.add hD) (hs2.div_const _), Summable.tsum_add hB hD, hDeq,
            tsum_div_const]
    linarith
  -- contradiction as x → 1
  set K := |B| + |D| + |C| + 1 with hK
  have hKpos : 0 < K := by positivity
  set x := 1 + min 1 (1 / (16 * K)) with hxdef
  have hm0 : 0 < min (1 : ℝ) (1 / (16 * K)) := lt_min one_pos (by positivity)
  have hxI : x ∈ Set.Ioc 1 2 := ⟨by linarith, by linarith [min_le_left (1 : ℝ) (1 / (16 * K))]⟩
  have h := key x hxI
  have hx1 : x - 1 = min 1 (1 / (16 * K)) := by rw [hxdef]; ring
  rw [hx1] at h
  have hTnn : 0 ≤ T := tsum_nonneg (fun n => by split_ifs; exacts [f4_nonneg n, le_rfl])
  have hle16 : min (1 : ℝ) (1 / (16 * K)) ≤ 1 / (16 * K) := min_le_right _ _
  have hinv : 16 * K ≤ 1 / min (1 : ℝ) (1 / (16 * K)) := by
    rw [le_div_iff₀ hm0]
    calc 16 * K * min 1 (1 / (16 * K)) ≤ 16 * K * (1 / (16 * K)) :=
          mul_le_mul_of_nonneg_left hle16 (by positivity)
      _ = 1 := by field_simp
  set u := 1 / min (1 : ℝ) (1 / (16 * K))
  have e1 : (1 / 4 : ℝ) / min 1 (1 / (16 * K)) = u / 4 := by simp only [u]; ring
  have e2 : T / min 1 (1 / (16 * K)) = T * u := by simp only [u]; ring
  rw [e1, e2] at h
  have : T * u ≤ u / 8 := by nlinarith
  have hB' : B ≤ |B| := le_abs_self B
  have hD' : D ≤ |D| := le_abs_self D
  have hC' : C ≤ |C| := le_abs_self C
  nlinarith


def good (P : Finset ℕ) (m : ℕ) : Prop := ∀ p ∈ P, ¬(p ∣ m ∧ ¬ p ^ 2 ∣ m)

instance (P : Finset ℕ) : DecidablePred (good P) := fun m => by
  unfold good; infer_instance

def cnt (P : Finset ℕ) (N : ℕ) : ℕ := ((Finset.Icc 1 N).filter (good P)).card

theorem card_mult (Q : ℕ → Prop) [DecidablePred Q] (d N : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 N).filter (fun m => Q m ∧ d ∣ m)).card =
      ((Finset.Icc 1 (N / d)).filter (fun k => Q (d * k))).card := by
  symm
  apply Finset.card_bij (fun k _ => d * k)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hk
    refine ⟨⟨?_, ?_⟩, h3, dvd_mul_right d k⟩
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd.ne' (by omega))
    · calc d * k ≤ d * (N / d) := Nat.mul_le_mul_left d h2
        _ ≤ N := Nat.mul_div_le N d
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hm
    obtain ⟨k, rfl⟩ := h4
    refine ⟨k, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, h3⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h1
      · exact hk
    · rw [Nat.le_div_iff_mul_le hd, mul_comm]; exact h2

theorem good_mul (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) (c k : ℕ)
    (hc : ∀ q ∈ P, Nat.Coprime q c) : good P (c * k) ↔ good P k := by
  unfold good
  apply forall_congr'; intro q
  apply imp_congr_right; intro hq
  have h1 : q ∣ c * k ↔ q ∣ k := (hc q hq).dvd_mul_left
  have h2 : q ^ 2 ∣ c * k ↔ q ^ 2 ∣ k := (Nat.Coprime.pow_left 2 (hc q hq)).dvd_mul_left
  rw [h1, h2]

theorem cnt_insert (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) (p : ℕ) (hp : p.Prime) (hpP : p ∉ P)
    (N : ℕ) : (cnt (insert p P) N : ℤ) = cnt P N - cnt P (N / p) + cnt P (N / p ^ 2) := by
  have hcop : ∀ q ∈ P, Nat.Coprime q p := by
    intro q hq
    exact (Nat.coprime_primes (hP q hq) hp).mpr (fun h => hpP (h ▸ hq))
  have hcop2 : ∀ q ∈ P, Nat.Coprime q (p ^ 2) := fun q hq => Nat.Coprime.pow_right 2 (hcop q hq)
  set S := Finset.Icc 1 N
  have e1 : cnt (insert p P) N = (S.filter (fun m => good P m ∧ ¬(p ∣ m ∧ ¬ p ^ 2 ∣ m))).card := by
    unfold cnt; congr 1; apply Finset.filter_congr; intro m _
    simp only [good, Finset.mem_insert, forall_eq_or_imp]; tauto
  have e2 : cnt P N = (S.filter (fun m => good P m ∧ ¬(p ∣ m ∧ ¬ p ^ 2 ∣ m))).card
      + (S.filter (fun m => good P m ∧ (p ∣ m ∧ ¬ p ^ 2 ∣ m))).card := by
    unfold cnt
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    · rw [Finset.disjoint_filter]; intro m _ h1 h2; exact h1.2 h2.2
  have e3 : (S.filter (fun m => good P m ∧ p ∣ m)).card
      = (S.filter (fun m => good P m ∧ (p ∣ m ∧ ¬ p ^ 2 ∣ m))).card
        + (S.filter (fun m => good P m ∧ p ^ 2 ∣ m)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hm, hg, hd⟩
        by_cases h2 : p ^ 2 ∣ m
        · exact Or.inr ⟨hm, hg, h2⟩
        · exact Or.inl ⟨hm, hg, hd, h2⟩
      · rintro (⟨hm, hg, hd, _⟩ | ⟨hm, hg, h2⟩)
        · exact ⟨hm, hg, hd⟩
        · exact ⟨hm, hg, (dvd_pow_self p two_ne_zero).trans h2⟩
    · rw [Finset.disjoint_filter]; intro m _ h1 h2; exact h1.2.2 h2.2
  have e4 : (S.filter (fun m => good P m ∧ p ∣ m)).card = cnt P (N / p) := by
    rw [card_mult (good P) p N hp.pos]; unfold cnt; congr 1
    apply Finset.filter_congr; intro k _; exact good_mul P hP p k hcop
  have e5 : (S.filter (fun m => good P m ∧ p ^ 2 ∣ m)).card = cnt P (N / p ^ 2) := by
    rw [card_mult (good P) (p ^ 2) N (pow_pos hp.pos 2)]; unfold cnt; congr 1
    apply Finset.filter_congr; intro k _; exact good_mul P hP (p ^ 2) k hcop2
  rw [e4, e5] at e3
  rw [e1]
  omega


theorem floor_err (N d : ℕ) (hd : 0 < d) : |((N / d : ℕ) : ℝ) - (N : ℝ) / d| ≤ 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
  have h2 : N < N / d * d + d := Nat.lt_div_mul_add hd
  have h3 : (N : ℝ) < ((N / d : ℕ) : ℝ) * d + d := by exact_mod_cast h2
  have h4 : (N : ℝ) / d < ((N / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hdR]; linarith
  rw [abs_le]; constructor <;> linarith

noncomputable def cf (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)

theorem factor_bounds (p : ℕ) (hp : 2 ≤ p) :
    0 ≤ 1 - 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 ∧ 1 - 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 ≤ 1 := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 1 / (p : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h2 : 1 / (p : ℝ) ^ 2 ≤ 1 / (p : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
  have h3 : 0 ≤ 1 / (p : ℝ) ^ 2 := by positivity
  constructor <;> linarith

theorem cf_bounds (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) : 0 ≤ cf P ∧ cf P ≤ 1 := by
  unfold cf
  constructor
  · apply Finset.prod_nonneg; intro p hp; exact (factor_bounds p (hP p hp).two_le).1
  · apply Finset.prod_le_one
    · intro p hp; exact (factor_bounds p (hP p hp).two_le).1
    · intro p hp; exact (factor_bounds p (hP p hp).two_le).2

theorem cnt_empty (N : ℕ) : cnt ∅ N = N := by
  unfold cnt
  rw [Finset.filter_true_of_mem (fun m _ => by simp [good])]
  simp

theorem cnt_approx (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) :
    ∃ E : ℝ, ∀ N : ℕ, |(cnt P N : ℝ) - cf P * N| ≤ E := by
  induction P using Finset.induction_on with
  | empty => exact ⟨0, fun N => by simp [cnt_empty, cf]⟩
  | insert p P hpP ih =>
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    obtain ⟨E, hE⟩ := ih hP'
    obtain ⟨hc0, hc1⟩ := cf_bounds P hP'
    refine ⟨3 * E + 2, fun N => ?_⟩
    have hrec := cnt_insert P hP' p hp hpP N
    have hrecR : (cnt (insert p P) N : ℝ) = cnt P N - cnt P (N / p) + cnt P (N / p ^ 2) := by
      exact_mod_cast hrec
    have hcf : cf (insert p P) = (1 - 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) * cf P := by
      unfold cf; rw [Finset.prod_insert hpP]
    rw [hrecR, hcf]
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have ea := floor_err N p hp.pos
    have eb := floor_err N (p ^ 2) (pow_pos hp.pos 2)
    have hE1 := hE N
    have hE2 := hE (N / p)
    have hE3 := hE (N / p ^ 2)
    push_cast at eb
    set c := cf P
    set a : ℝ := ((N / p : ℕ) : ℝ)
    set b : ℝ := ((N / p ^ 2 : ℕ) : ℝ)
    have hid : (cnt P N : ℝ) - cnt P (N / p) + cnt P (N / p ^ 2)
        - (1 - 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) * c * N
        = ((cnt P N : ℝ) - c * N) - ((cnt P (N / p) : ℝ) - c * a) + ((cnt P (N / p ^ 2) : ℝ) - c * b)
          + c * ((N : ℝ) / p - a) - c * ((N : ℝ) / (p : ℝ) ^ 2 - b) := by
      field_simp; ring
    rw [hid]
    have t4 : |c * ((N : ℝ) / p - a)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hc0, abs_sub_comm]
      calc c * |a - (N : ℝ) / p| ≤ 1 * 1 := mul_le_mul hc1 ea (abs_nonneg _) zero_le_one
        _ = 1 := by norm_num
    have t5 : |c * ((N : ℝ) / (p : ℝ) ^ 2 - b)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hc0, abs_sub_comm]
      calc c * |b - (N : ℝ) / (p : ℝ) ^ 2| ≤ 1 * 1 := mul_le_mul hc1 eb (abs_nonneg _) zero_le_one
        _ = 1 := by norm_num
    rw [abs_le] at hE1 hE2 hE3 t4 t5 ⊢
    constructor <;> linarith [hE1.1, hE1.2, hE2.1, hE2.2, hE3.1, hE3.2, t4.1, t4.2, t5.1, t5.2]


open ArithmeticFunction in
theorem nonterm_good (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime ∧ q % 5 = 4) (m : ℕ)
    (hm : ¬ 5 ∣ ArithmeticFunction.sigma 1 m) : good P m := by
  intro p hpP ⟨hd, hnd⟩
  obtain ⟨hp, hp5⟩ := hP p hpP
  obtain ⟨k, rfl⟩ := hd
  have hk : ¬ p ∣ k := by
    rintro ⟨j, rfl⟩; exact hnd ⟨j, by ring⟩
  have hcop : Nat.Coprime p k := (Nat.Prime.coprime_iff_not_dvd hp).mpr hk
  have hs : ArithmeticFunction.sigma 1 (p * k) = ArithmeticFunction.sigma 1 p * ArithmeticFunction.sigma 1 k := isMultiplicative_sigma.map_mul_of_coprime hcop
  have hsp : ArithmeticFunction.sigma 1 p = p + 1 := by
    have := sigma_one_apply_prime_pow (i := 1) hp
    simp only [pow_one] at this
    rw [this]; simp [Finset.sum_range_succ]; ring
  apply hm
  rw [hs, hsp]
  exact Dvd.dvd.mul_right (by omega) _

theorem prod_small : ∃ P : Finset ℕ, (∀ q ∈ P, q.Prime ∧ q % 5 = 4) ∧ cf P ≤ 1 / 3 := by
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg f4_nonneg).mp not_summable_f4
  obtain ⟨Y, hY⟩ := (hdiv.eventually (Filter.eventually_ge_atTop (4 : ℝ))).exists
  refine ⟨(Finset.range Y).filter (fun n => n.Prime ∧ n % 5 = 4), ?_, ?_⟩
  · intro q hq; exact (Finset.mem_filter.mp hq).2
  set P := (Finset.range Y).filter (fun n => n.Prime ∧ n % 5 = 4)
  have hsum : ∑ i ∈ Finset.range Y, f4 i = ∑ p ∈ P, (1 : ℝ) / p := by
    rw [Finset.sum_filter]; rfl
  have hle : cf P ≤ ∏ p ∈ P, Real.exp (-(1 / (2 * (p : ℝ)))) := by
    unfold cf
    apply Finset.prod_le_prod
    · intro p hp
      exact (factor_bounds p (Finset.mem_filter.mp hp).2.1.two_le).1
    · intro p hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.two_le
      have hb : 1 / (p : ℝ) ^ 2 ≤ 1 / (2 * p) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have he := Real.add_one_le_exp (-(1 / (2 * (p : ℝ))))
      have : 1 / (p : ℝ) = 2 * (1 / (2 * p)) := by field_simp
      linarith
  rw [← Real.exp_sum] at hle
  have hs2 : ∑ p ∈ P, -(1 / (2 * (p : ℝ))) = -(1 / 2) * ∑ p ∈ P, (1 : ℝ) / p := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _
    field_simp
  rw [hs2, ← hsum] at hle
  have hexp : Real.exp (-(1 / 2) * ∑ i ∈ Finset.range Y, f4 i) ≤ Real.exp (-2) :=
    Real.exp_le_exp.mpr (by linarith)
  have h3 : Real.exp (-2) ≤ 1 / 3 := by
    have := Real.add_one_le_exp (2 : ℝ)
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 2) (by norm_num)]
    linarith
  linarith

end OMA.Aux_a274397

open OMA.S_oeis_a274397 OMA.Aux_a274397 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a274397.main) := by
  classical
  intro h
  obtain ⟨P, hP, hc⟩ := prod_small
  have hPp : ∀ q ∈ P, q.Prime := fun q hq => (hP q hq).1
  obtain ⟨E, hE⟩ := cnt_approx P hPp
  have hc0 := (cf_bounds P hPp).1
  have hinf : (Set.ofPred isTerm).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    refine ⟨19 * (19 * N + 1), ?_, by omega⟩
    show isTerm _
    refine ⟨by positivity, ?_⟩
    by_contra hn
    have := nonterm_good {19} (by intro q hq; rw [Finset.mem_singleton] at hq; subst hq; norm_num) (19 * (19 * N + 1)) hn
    apply this 19 (Finset.mem_singleton_self 19)
    refine ⟨dvd_mul_right 19 _, ?_⟩
    rintro ⟨j, hj⟩
    omega
  have hbound : ∀ k : ℕ, 1 ≤ k → (a k : ℝ) ≤ 3 / 2 * (k + E) := by
    intro k hk
    set m := Nat.nth isTerm (k - 1) with hmdef
    have ham : a k = m := rfl
    have hcount : Nat.count isTerm m = k - 1 := Nat.count_nth_of_infinite hinf (k - 1)
    have hmem : isTerm m := Nat.nth_mem_of_infinite hinf (k - 1)
    have hc1 : Nat.count isTerm (m + 1) = k := by
      rw [Nat.count_succ, hcount, if_pos hmem]; omega
    rw [Nat.count_eq_card_filter_range] at hc1
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 m) isTerm
    have hA : ((Finset.Icc 1 m).filter isTerm).card ≤ k := by
      rw [← hc1]; apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hx ⊢
      exact ⟨by omega, hx.2⟩
    have hB : ((Finset.Icc 1 m).filter (fun x => ¬ isTerm x)).card ≤ cnt P m := by
      unfold cnt; apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      refine ⟨hx.1, nonterm_good P hP x ?_⟩
      intro h5; exact hx.2 ⟨by omega, h5⟩
    simp only [Nat.card_Icc, add_tsub_cancel_right] at hsplit
    have hm : (m : ℝ) ≤ k + cnt P m := by exact_mod_cast (by omega : m ≤ k + cnt P m)
    have he := (abs_le.mp (hE m)).2
    rw [ham]
    have : cf P * m ≤ 1 / 3 * m := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m)
    linarith
  have hev1 : ∀ᶠ k : ℕ in Filter.atTop, (7 / 4 : ℝ) < (a k : ℝ) / k :=
    h.eventually (lt_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ k : ℕ in Filter.atTop, (⌈6 * |E|⌉₊ + 1 : ℕ) ≤ k := Filter.eventually_ge_atTop _
  obtain ⟨k, h1, h2⟩ := (hev1.and hev2).exists
  have hk1 : 1 ≤ k := by omega
  have hkR : (6 * |E| : ℝ) < k := by
    have := Nat.le_ceil (6 * |E|)
    have h2' : ((⌈6 * |E|⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast h2
    push_cast at h2'; linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hb := hbound k hk1
  rw [lt_div_iff₀ hkpos] at h1
  have := le_abs_self E
  linarith
