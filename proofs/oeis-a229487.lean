import OMAStatements.S_oeis_a229487

namespace A229487Aux

open OMA.S_oeis_a229487

def isPrimeB (p : ℕ) : Bool := 2 ≤ p && (List.range p).all (fun d => d < 2 || p % d != 0)

theorem isPrimeB_iff (p : ℕ) : isPrimeB p = true ↔ p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine Nat.prime_def_lt.mpr ⟨h2, fun m hm hdvd => ?_⟩
    rcases h m hm with h1 | h1
    · interval_cases m
      · simp at hdvd; omega
      · rfl
    · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) h1
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases h2 : d < 2
    · exact Or.inl h2
    · right
      intro hmod
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

def candB (m : ℕ) : List ℕ := (List.range (m + 2)).filter (fun c => m % (c - 1) == 0 && isPrimeB c)

theorem mem_candB {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hd : p - 1 ∣ m) : p ∈ candB m := by
  have hle : p - 1 ≤ m := Nat.le_of_dvd hm hd
  simp only [candB, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  exact ⟨by omega, Nat.mod_eq_zero_of_dvd hd, (isPrimeB_iff p).mpr hp⟩

def powLoop (c m : ℕ) (g : ℕ → List ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, e, pk =>
    if m < e then [] else
    (if m % e = 0 then (g (m / e)).map (fun r => pk * r) else []) ++ powLoop c m g fuel (e * c) (pk * c)

def inv : List ℕ → ℕ → List ℕ
  | [], m => if m = 1 then [1] else []
  | c :: cs, m => inv cs m ++ (if isPrimeB c then powLoop c m (fun m' => inv cs m') (m + 1) (c - 1) c else [])

theorem powLoop_mem (c m : ℕ) (g : ℕ → List ℕ) (hc : 1 ≤ c) (hm : 0 < m) :
    ∀ (i fuel e pk : ℕ), i < fuel → e * c ^ i ∣ m → ∀ r ∈ g (m / (e * c ^ i)),
      pk * c ^ i * r ∈ powLoop c m g fuel e pk := by
  intro i
  induction i with
  | zero =>
    intro fuel e pk hf hd r hr
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [pow_zero, mul_one] at hd hr ⊢
    have hle : e ≤ m := Nat.le_of_dvd hm hd
    simp only [powLoop, if_neg (show ¬ m < e by omega), Nat.mod_eq_zero_of_dvd hd, if_true,
      List.mem_append, List.mem_map]
    exact Or.inl ⟨r, hr, rfl⟩
  | succ i ih =>
    intro fuel e pk hf hd r hr
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hci : 1 ≤ c ^ (i + 1) := Nat.one_le_pow _ _ hc
    have hle : e * c ^ (i + 1) ≤ m := Nat.le_of_dvd hm hd
    have hle2 : e ≤ m := le_trans (Nat.le_mul_of_pos_right e hci) hle
    simp only [powLoop, if_neg (show ¬ m < e by omega), List.mem_append]
    right
    have h1 : e * c * c ^ i = e * c ^ (i + 1) := by ring
    have h2 : pk * c * c ^ i * r = pk * c ^ (i + 1) * r := by ring
    rw [← h2]
    apply ih f (e * c) (pk * c) (by omega) (by rw [h1]; exact hd) r (by rw [h1]; exact hr)

theorem inv_complete : ∀ (cs : List ℕ) (x : ℕ), 0 < x → (∀ p, p.Prime → p ∣ x → p ∈ cs) →
    x ∈ inv cs (Nat.totient x) := by
  intro cs
  induction cs with
  | nil =>
    intro x hx hp
    have hx1 : x = 1 := by
      by_contra h
      obtain ⟨p, hp1, hp2⟩ := Nat.exists_prime_and_dvd h
      exact absurd (hp p hp1 hp2) (List.not_mem_nil)
    subst hx1
    simp [inv]
  | cons c cs ih =>
    intro x hx hp
    by_cases h : c.Prime ∧ c ∣ x
    · obtain ⟨hc, hcx⟩ := h
      have hx0 : x ≠ 0 := by omega
      set k := x.factorization c with hk
      have hk1 : 1 ≤ k := hc.factorization_pos_of_dvd hx0 hcx
      set r := x / c ^ k with hr
      have hxr : c ^ k * r = x := Nat.ordProj_mul_ordCompl_eq_self x c
      have hcop : Nat.Coprime c r := Nat.coprime_ordCompl hc hx0
      have hr0 : 0 < r := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · rw [h0, mul_zero] at hxr; omega
        · exact h0
      have hphi : Nat.totient x = (c - 1) * c ^ (k - 1) * Nat.totient r := by
        rw [← hxr, Nat.totient_mul (Nat.Coprime.pow_left k hcop), Nat.totient_prime_pow hc (by omega)]
        ring
      have hrin : r ∈ inv cs (Nat.totient r) := by
        apply ih r hr0
        intro p hpp hpr
        have hpx : p ∣ x := by rw [← hxr]; exact Dvd.dvd.mul_left hpr _
        rcases List.mem_cons.mp (hp p hpp hpx) with h | h
        · subst h
          exact absurd (Nat.Coprime.eq_one_of_dvd hcop hpr) hpp.one_lt.ne'
        · exact h
      have hm : 0 < Nat.totient x := Nat.totient_pos.mpr hx
      simp only [inv, (isPrimeB_iff c).mpr hc, if_true, List.mem_append]
      right
      have hlt : k - 1 < Nat.totient x + 1 := by
        have h1 : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
        have h2 : 2 ^ (k - 1) ≤ c ^ (k - 1) := Nat.pow_le_pow_left hc.two_le _
        have h3 : c ^ (k - 1) ≤ Nat.totient x := by
          apply Nat.le_of_dvd hm
          rw [hphi]
          exact Dvd.intro_left _ (by ring : (c - 1) * Nat.totient r * c ^ (k - 1) = _)
        omega
      have hdvd : (c - 1) * c ^ (k - 1) ∣ Nat.totient x := by rw [hphi]; exact Dvd.intro _ rfl
      have hdiv : Nat.totient x / ((c - 1) * c ^ (k - 1)) = Nat.totient r := by
        rw [hphi]
        apply Nat.mul_div_cancel_left
        have : 0 < c - 1 := by have := hc.two_le; omega
        exact Nat.mul_pos this (pow_pos hc.pos _)
      have := powLoop_mem c (Nat.totient x) (fun m' => inv cs m') hc.one_lt.le hm (k - 1)
        (Nat.totient x + 1) (c - 1) c hlt hdvd r (by rw [hdiv]; exact hrin)
      have heq : c * c ^ (k - 1) * r = x := by
        rw [← hxr, ← pow_succ']
        congr 2
        omega
      rw [heq] at this
      exact this
    · have hp' : ∀ p, p.Prime → p ∣ x → p ∈ cs := by
        intro p hpp hpx
        rcases List.mem_cons.mp (hp p hpp hpx) with h' | h'
        · subst h'; exact absurd ⟨hpp, hpx⟩ h
        · exact h'
      simp only [inv, List.mem_append]
      exact Or.inl (ih x hx hp')

def closedB (T : List ℕ) : Bool :=
  T.all (fun y => if y = 0 then true else if y = 1 then T.contains 0 else
    if (y - 1) % 2 = 1 ∧ 3 ≤ y then true else (inv (candB (y - 1)) (y - 1)).all (fun x => T.contains x))

theorem closed_spec (T : List ℕ) (hT : closedB T = true) :
    ∀ y ∈ T, ∀ x, f x = y → x ∈ T := by
  intro y hy x hfx
  simp only [closedB, List.all_eq_true] at hT
  have h := hT y hy
  simp only [f] at hfx
  have hy0 : y ≠ 0 := by omega
  rw [if_neg hy0] at h
  by_cases hy1 : y = 1
  · rw [if_pos hy1] at h
    have : Nat.totient x = 0 := by omega
    rw [Nat.totient_eq_zero] at this
    subst this
    simpa using h
  · rw [if_neg hy1] at h
    have hx0 : 0 < x := by
      have h1 : Nat.totient x ≠ 0 := by omega
      rw [Ne, Nat.totient_eq_zero] at h1
      omega
    have hm : Nat.totient x = y - 1 := by omega
    by_cases hodd : (y - 1) % 2 = 1 ∧ 3 ≤ y
    · exfalso
      have hgt : 1 < Nat.totient x := by omega
      have hx2 : 2 < x := by
        by_contra hc
        interval_cases x <;> simp at hgt
      have := Nat.totient_even hx2
      rw [hm] at this
      obtain ⟨t, ht⟩ := this
      omega
    · rw [if_neg hodd] at h
      simp only [List.all_eq_true, List.contains_iff_mem] at h
      apply h
      rw [← hm]
      apply inv_complete _ x hx0
      intro p hp hpx
      apply mem_candB (by omega) hp
      rw [← Nat.totient_prime hp]
      exact Nat.totient_dvd_of_dvd hpx

theorem iter_mem (T : List ℕ) (hT : closedB T = true) (P : ℕ) (hP : P ∈ T) :
    ∀ k x, f^[k] x = P → x ∈ T := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [Function.iterate_zero, id_eq] at hx
    subst hx
    exact hP
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply] at hx
    exact closed_spec T hT (f x) (ih (f x) hx) x rfl

theorem count_eq (n : ℕ) : Nat.count Nat.Prime n = ((List.range n).filter isPrimeB).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, ih, List.range_succ, List.filter_append, List.length_append]
    congr 1
    by_cases h : n.Prime
    · simp [h, (isPrimeB_iff n).mpr h]
    · have : isPrimeB n = false := by
        rcases hb : isPrimeB n with _ | _
        · rfl
        · exact absurd ((isPrimeB_iff n).mp hb) h
      simp [h, this]

theorem solve (i P v k : ℕ) (T : List ℕ)
    (hc : (((List.range P).filter isPrimeB).length == i && isPrimeB P && f^[k] v == P &&
      T.contains P && closedB T && T.all (fun x => decide (x ≤ v))) = true) :
    IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime i} v := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.all_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hcount, hprime⟩, htraj⟩, hPT⟩, hcl⟩, hle⟩ := hc
  have hnth : Nat.nth Nat.Prime i = P := by
    rw [← hcount, ← count_eq]
    exact Nat.nth_count ((isPrimeB_iff P).mp hprime)
  rw [hnth]
  refine ⟨⟨k, htraj⟩, ?_⟩
  rintro x ⟨j, hj⟩
  exact hle x (iter_mem T hcl P hPT j x hj)


theorem case0 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 0} 2 :=
  solve 0 2 2 0 [2,1,0] (by decide +kernel)

theorem case1 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 1} 6 :=
  solve 1 3 6 1 [3,4,6] (by decide +kernel)

theorem case2 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 2} 12 :=
  solve 2 5 12 1 [5,8,10,12] (by decide +kernel)

theorem case3 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 3} 30 :=
  solve 3 7 30 2 [7,9,14,18,15,16,20,24,30] (by decide +kernel)

theorem case4 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 4} 22 :=
  solve 4 11 22 1 [11,22] (by decide +kernel)

theorem case5 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 5} 138 :=
  solve 5 13 138 4 [13,21,26,28,36,42,25,33,44,50,66,51,64,68,80,96,102,120,35,39,45,52,56,70,72,78,84,90,69,92,138] (by decide +kernel)

theorem case6 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 6} 60 :=
  solve 6 17 60 1 [17,32,34,40,48,60] (by decide +kernel)

theorem case7 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 7} 54 :=
  solve 7 19 54 1 [19,27,38,54] (by decide +kernel)

theorem case8 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 8} 46 :=
  solve 8 23 46 1 [23,46] (by decide +kernel)

theorem case9 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 9} 58 :=
  solve 9 29 58 1 [29,58] (by decide +kernel)

theorem case10 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 10} 62 :=
  solve 10 31 62 1 [31,62] (by decide +kernel)

theorem case11 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 11} 174 :=
  solve 11 37 174 2 [37,57,63,74,76,108,114,126,87,116,174] (by decide +kernel)

theorem case12 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 12} 498 :=
  solve 12 41 498 4 [41,55,75,82,88,100,110,132,150,81,162,123,164,165,176,200,220,246,264,300,330,249,332,498] (by decide +kernel)

theorem case13 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 13} 510 :=
  solve 13 43 510 5 [43,49,86,98,65,104,105,112,130,140,144,156,168,180,210,159,212,318,85,128,136,160,170,192,204,240,129,147,172,196,258,294,255,256,272,320,340,384,408,480,510] (by decide +kernel)

theorem case14 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 14} 94 :=
  solve 14 47 94 1 [47,94] (by decide +kernel)

theorem case15 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 15} 106 :=
  solve 15 53 106 1 [53,106] (by decide +kernel)

theorem case16 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 16} 118 :=
  solve 16 59 118 1 [59,118] (by decide +kernel)

theorem case17 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 17} 4314 :=
  solve 17 61 4314 8 [61,77,93,99,122,124,154,186,198,141,188,282,213,284,426,321,428,642,425,561,615,656,704,748,800,820,850,880,984,1056,1122,1200,1230,1320,725,843,957,1065,1124,1136,1276,1420,1450,1686,1704,1914,2130,1437,1916,2874,2157,2876,4314,535,856,1070,1284] (by decide +kernel)

theorem case18 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 18} 134 :=
  solve 18 67 134 1 [67,134] (by decide +kernel)

theorem case19 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 19} 142 :=
  solve 19 71 142 1 [71,142] (by decide +kernel)

theorem case20 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 20} 1038 :=
  solve 20 73 1038 4 [73,91,95,111,117,135,146,148,152,182,190,216,222,228,234,252,270,177,236,354,267,345,356,368,460,534,552,690,519,692,1038,121,242,143,155,175,183,225,231,244,248,286,308,310,350,366,372,396,450,462,339,435,452,464,580,678,696,870] (by decide +kernel)

theorem case21 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 21} 158 :=
  solve 21 79 158 1 [79,158] (by decide +kernel)

theorem case22 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 22} 166 :=
  solve 22 83 166 1 [83,166] (by decide +kernel)

theorem case23 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 23} 276 :=
  solve 23 89 276 1 [89,115,178,184,230,276] (by decide +kernel)

theorem case24 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 24} 420 :=
  solve 24 97 420 1 [97,119,153,194,195,208,224,238,260,280,288,306,312,336,360,390,420] (by decide +kernel)

theorem case25 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 25} 250 :=
  solve 25 101 250 1 [101,125,202,250] (by decide +kernel)

theorem case26 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 26} 206 :=
  solve 26 103 206 1 [103,206] (by decide +kernel)

theorem case27 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 27} 214 :=
  solve 27 107 214 1 [107,214] (by decide +kernel)

theorem case28 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 28} 750 :=
  solve 28 109 750 3 [109,133,171,189,218,266,324,342,378,161,201,207,268,322,402,414,275,303,375,404,500,550,606,750,187,205,328,352,374,400,410,440,492,528,600,660,309,412,618] (by decide +kernel)

theorem case29 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 29} 1758 :=
  solve 29 113 1758 5 [113,145,226,232,290,348,185,219,273,285,292,296,304,315,364,370,380,432,438,444,456,468,504,540,546,570,630,289,411,548,578,822,323,365,455,459,555,584,585,592,608,646,728,730,740,760,864,876,888,910,912,918,936,1008,1080,1092,1110,1140,1170,1260,879,1172,1758,235,376,470,564] (by decide +kernel)

theorem case30 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 30} 254 :=
  solve 30 127 254 1 [127,254] (by decide +kernel)

theorem case31 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 31} 262 :=
  solve 31 131 262 1 [131,262] (by decide +kernel)

theorem case32 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 32} 274 :=
  solve 32 137 274 1 [137,274] (by decide +kernel)

theorem case33 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 33} 278 :=
  solve 33 139 278 1 [139,278] (by decide +kernel)

theorem case34 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 34} 298 :=
  solve 34 149 298 1 [149,298] (by decide +kernel)

theorem case35 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 35} 302 :=
  solve 35 151 302 1 [151,302] (by decide +kernel)

theorem case36 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 36} 1182 :=
  solve 36 157 1182 4 [157,169,237,314,316,338,474,203,215,245,261,344,392,406,430,490,516,522,588,393,524,786,591,788,1182] (by decide +kernel)

theorem case37 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 37} 486 :=
  solve 37 163 486 1 [163,243,326,486] (by decide +kernel)

theorem case38 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 38} 334 :=
  solve 38 167 334 1 [167,334] (by decide +kernel)

theorem case39 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 39} 346 :=
  solve 39 173 346 1 [173,346] (by decide +kernel)

theorem case40 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 40} 358 :=
  solve 40 179 358 1 [179,358] (by decide +kernel)

theorem case41 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 41} 6360 :=
  solve 41 181 6360 8 [181,209,217,279,297,362,418,434,558,594,447,596,894,247,259,327,333,351,399,405,436,494,518,532,648,654,666,684,702,756,798,810,501,668,1002,625,753,1004,1250,1506,689,785,845,939,1113,1185,1252,1256,1264,1352,1378,1484,1570,1580,1690,1878,1884,1896,1908,2028,2226,2370,1779,2235,2372,2384,2980,3558,3576,4470,1671,2228,3342,985,1576,1970,2364,1079,1743,2158,2324,2988,3486,865,1384,1730,2076,949,1235,1295,1299,1377,1443,1533,1635,1665,1732,1744,1755,1898,1924,1976,1995,2044,2072,2128,2180,2470,2590,2592,2598,2616,2628,2660,2664,2736,2754,2808,2886,2964,3024,3066,3108,3192,3240,3270,3276,3330,3420,3510,3780,3990,2703,3392,3604,4240,5088,5406,6360,2595,2768,3460,4152,5190,265,424,530,636,299,335,483,536,598,644,670,804,828,966] (by decide +kernel)

theorem case42 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 42} 382 :=
  solve 42 191 382 1 [191,382] (by decide +kernel)

theorem case43 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 43} 1614 :=
  solve 43 193 1614 3 [193,221,291,357,386,388,416,442,448,476,520,560,576,582,612,624,672,714,720,780,840,537,716,1074,807,1076,1614,253,363,484,506,726,301,381,387,441,508,602,762,774,882,575,605,759,968,1012,1150,1210,1452,1518,573,764,1146,341,453,604,682,906,681,908,1362] (by decide +kernel)

theorem case44 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 44} 394 :=
  solve 44 197 394 1 [197,394] (by decide +kernel)

theorem case45 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 45} 398 :=
  solve 45 199 398 1 [199,398] (by decide +kernel)

theorem case46 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 46} 422 :=
  solve 46 211 422 1 [211,422] (by decide +kernel)

theorem case47 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 47} 446 :=
  solve 47 223 446 1 [223,446] (by decide +kernel)

theorem case48 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 48} 454 :=
  solve 48 227 454 1 [227,454] (by decide +kernel)

theorem case49 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 49} 458 :=
  solve 49 229 458 1 [229,458] (by decide +kernel)

theorem case50 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 50} 5898 :=
  solve 50 233 5898 7 [233,295,466,472,590,708,343,686,361,722,403,407,427,475,543,549,627,651,675,693,724,806,814,836,854,868,950,1086,1098,1116,1188,1254,1302,1350,1386,1041,1388,2082,1325,1563,1749,1965,2084,2096,2332,2620,2650,3126,3144,3498,3930,2949,3932,5898] (by decide +kernel)

theorem case51 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 51} 478 :=
  solve 51 239 478 1 [239,478] (by decide +kernel)

theorem case52 : IsGreatest {x : ℕ | ∃ k : ℕ, f^[k] x = Nat.nth Nat.Prime 52} 54582 :=
  solve 52 241 54582 11 [241,287,305,325,369,385,429,465,482,488,495,496,525,572,574,610,616,620,650,700,732,738,744,770,792,858,900,924,930,990,1050,789,1052,1578,699,885,932,944,1180,1398,1416,1770,1329,1772,2658,2505,2672,3340,4008,5010,485,579,595,663,765,772,776,832,884,896,952,970,1040,1120,1152,1158,1164,1190,1224,1248,1326,1344,1428,1440,1530,1560,1680,1149,1532,2298,705,752,940,1128,1410,1059,1173,1335,1412,1424,1472,1564,1780,1840,2118,2136,2208,2346,2670,2760,1761,2348,3522,2057,2225,2643,2829,2937,3524,3772,3795,3872,3916,4048,4114,4450,4600,4840,5060,5286,5658,5808,5874,6072,6900,7260,7590,2785,4456,5570,6684,3029,3835,4893,5235,5584,6058,6136,6195,6524,6608,6980,7670,8260,8376,8388,8496,9204,9786,9912,10470,10620,12390,7341,9788,14682,11013,14684,22026,16521,22028,33042,20675,27291,36388,41350,54582,489,513,567,652,972,978,1026,1134,771,1024,1028,1088,1280,1360,1536,1542,1632,1920,2040] (by decide +kernel)

end A229487Aux

open OMA.S_oeis_a229487 in
theorem OMA.solution : type_of% @OMA.S_oeis_a229487.main := by
  intro i hi
  simp only [vals, List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact A229487Aux.case0
  · exact A229487Aux.case1
  · exact A229487Aux.case2
  · exact A229487Aux.case3
  · exact A229487Aux.case4
  · exact A229487Aux.case5
  · exact A229487Aux.case6
  · exact A229487Aux.case7
  · exact A229487Aux.case8
  · exact A229487Aux.case9
  · exact A229487Aux.case10
  · exact A229487Aux.case11
  · exact A229487Aux.case12
  · exact A229487Aux.case13
  · exact A229487Aux.case14
  · exact A229487Aux.case15
  · exact A229487Aux.case16
  · exact A229487Aux.case17
  · exact A229487Aux.case18
  · exact A229487Aux.case19
  · exact A229487Aux.case20
  · exact A229487Aux.case21
  · exact A229487Aux.case22
  · exact A229487Aux.case23
  · exact A229487Aux.case24
  · exact A229487Aux.case25
  · exact A229487Aux.case26
  · exact A229487Aux.case27
  · exact A229487Aux.case28
  · exact A229487Aux.case29
  · exact A229487Aux.case30
  · exact A229487Aux.case31
  · exact A229487Aux.case32
  · exact A229487Aux.case33
  · exact A229487Aux.case34
  · exact A229487Aux.case35
  · exact A229487Aux.case36
  · exact A229487Aux.case37
  · exact A229487Aux.case38
  · exact A229487Aux.case39
  · exact A229487Aux.case40
  · exact A229487Aux.case41
  · exact A229487Aux.case42
  · exact A229487Aux.case43
  · exact A229487Aux.case44
  · exact A229487Aux.case45
  · exact A229487Aux.case46
  · exact A229487Aux.case47
  · exact A229487Aux.case48
  · exact A229487Aux.case49
  · exact A229487Aux.case50
  · exact A229487Aux.case51
  · exact A229487Aux.case52
