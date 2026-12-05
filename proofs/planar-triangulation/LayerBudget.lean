import Std

namespace LayerBudget

/-- Tail budget g, total dimensions n. Extra permits arbitrary unused budget
or a per-layer charge exceeding the displayed minimum. -/
inductive Profile : Int → Int → Prop
  | stop {g : Int} (hg : 0 ≤ g) : Profile g 0
  | extra {g n : Int} : Profile g n → Profile (g+1) n
  | one {g n : Int} : 1 ≤ g → Profile g n → Profile (g+3) (n+1)
  | two {g n : Int} : 2 ≤ g → Profile g n → Profile (g+4) (n+2)
  | many {g n a : Int} : 3 ≤ a → a ≤ g → Profile g n → Profile (g+5) (n+a)

def numerator (g : Int) : Int := g*g - 5*g + 14

private theorem positive (g : Int) : 0 ≤ numerator g := by
  have : 4 * numerator g = (2*g-5)^2+31 := by simp [numerator]; grind
  have := Int.sq_nonneg (2*g-5)
  omega

private theorem budget {g n : Int} (p : Profile g n) :
    0 ≤ g ∧ (g ≤ 3 → n=0) ∧ 10*n ≤ numerator g := by
  induction p with
  | stop hg => exact ⟨hg, by simp, by simpa using positive _⟩
  | @extra g n p ih =>
    obtain ⟨hg, small, bound⟩ := ih
    have step : numerator (g+1) = numerator g + 2*g-4 := by simp [numerator]; grind
    refine ⟨by omega, by omega, ?_⟩
    by_cases h : g ≤ 2
    · have hn := small (by omega)
      simpa [hn] using positive (g+1)
    · omega
  | @one g n low p ih =>
    obtain ⟨hg, small, bound⟩ := ih
    have step : numerator (g+3) = numerator g + 6*g-6 := by simp [numerator]; grind
    refine ⟨by omega, by omega, ?_⟩
    by_cases h : g ≤ 2
    · have hn := small (by omega)
      have hg' : g=1 ∨ g=2 := by omega
      rcases hg' with rfl | rfl <;> simp [hn, numerator]
    · omega
  | @two g n low p ih =>
    obtain ⟨hg, small, bound⟩ := ih
    have step : numerator (g+4) = numerator g + 8*g-4 := by simp [numerator]; grind
    refine ⟨by omega, by omega, ?_⟩
    by_cases h : g ≤ 2
    · have hn := small (by omega)
      have : g=2 := by omega
      simp [hn, this, numerator]
    · omega
  | @many g n a amin tail p ih =>
    obtain ⟨hg, small, bound⟩ := ih
    have step : numerator (g+5) = numerator g + 10*g := by simp [numerator]; grind
    exact ⟨by omega, by omega, by omega⟩

theorem envelope {g n : Int} (p : Profile g n) :
    n ≤ (g*g - 5*g + 14)/10 := by
  have h := (budget p).2.2
  unfold numerator at h
  omega

/-- Enlarge a certified budget by any nonnegative integer amount. -/
theorem weaken {a b n : Int} (p : Profile a n) (h : a ≤ b) : Profile b n := by
  have inc (t : Nat) : Profile (a+(t : Int)) n := by
    induction t with
    | zero => simpa using p
    | succ t ih => simpa [Int.add_assoc] using Profile.extra ih
  have hc : 0 ≤ b-a := by omega
  have e : a+((b-a).toNat : Int) = b := by
    rw [Int.toNat_of_nonneg hc]
    omega
  exact e ▸ inc (b-a).toNat

/-- The first entry of each layer is its size, the second its actual growth.
The reserve is any growth remaining beyond the last nonempty source layer. -/
def growth (ls : List (Int × Int)) (reserve : Int) : Int :=
  (ls.map Prod.snd).sum + reserve

def mass (ls : List (Int × Int)) : Int := (ls.map Prod.fst).sum

def required (x : Int) : Int := if x = 1 then 3 else if x = 2 then 4 else 5

def Admissible (reserve : Int) : List (Int × Int) → Prop
  | [] => 0 ≤ reserve
  | (x,d)::tail => 0 < x ∧ required x ≤ d ∧ x ≤ growth tail reserve ∧
      Admissible reserve tail

theorem profile_of_layers (ls : List (Int × Int)) (reserve : Int)
    (h : Admissible reserve ls) : Profile (growth ls reserve) (mass ls) := by
  induction ls with
  | nil => simpa [mass, growth] using (Profile.stop h)
  | cons hd tail ih =>
    obtain ⟨x,d⟩ := hd
    obtain ⟨pos, charge, tailbound, rem⟩ := h
    have p := ih rem
    have growth_eq : growth ((x,d)::tail) reserve = growth tail reserve + d := by
      simp [growth]; omega
    have mass_eq : mass ((x,d)::tail) = mass tail + x := by
      simp [mass]; omega
    rw [growth_eq, mass_eq]
    by_cases h1 : x=1
    · subst x
      simp [required] at charge
      exact weaken (Profile.one tailbound p) (by omega)
    by_cases h2 : x=2
    · subst x
      simp [required] at charge
      exact weaken (Profile.two tailbound p) (by omega)
    simp [required, h1, h2] at charge
    exact weaken (Profile.many (by omega) tailbound p) (by omega)

theorem charged_layer_bound (ls : List (Int × Int)) (reserve : Int)
    (h : Admissible reserve ls) :
    mass ls ≤ ((growth ls reserve)^2 - 5 * growth ls reserve + 14)/10 := by
  simpa [Int.pow_succ] using envelope (profile_of_layers ls reserve h)

#print axioms envelope
#print axioms charged_layer_bound
end LayerBudget
