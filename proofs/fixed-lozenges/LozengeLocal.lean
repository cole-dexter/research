import LozengeCount

/-!
# Locality of the rooted deletion ratio in barycentric coordinates

Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra.
-/

namespace Lozenge

private theorem foldSame {A U : Type*} {l : List A} {f g : U → A → U}
    (h : ∀ z ∈ l, ∀ u, f u z = g u z) (u : U) : l.foldl f u = l.foldl g u := by
  induction l generalizing u with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [h a (by simp)]
    exact ih (fun z hz => h z (by simp [hz])) _

private def series {A : Type*} [DecidableEq A] (nb : A → List A) (x : A) (del : List A) :
    ℕ → List ℕ
  | 0 => [1]
  | d+1 =>
    let rows := (nb x).filter fun y => !(del.contains y)
    let s := rows.foldl (fun acc y => List.zipWith (·+·) acc (series nb y (x::del) d))
      (List.replicate (d+1) 0)
    (reciprocalRev s (d+1)).reverse

private theorem codedSeries (n x : ℕ) (del : List ℕ) (d : ℕ) :
    series (neighbors n) x del d = ratio n x del d := by
  induction d generalizing x del with
  | zero => rfl
  | succ d ih => simp [series,ratio,ih]

private theorem seriesMap {A B : Type*} [DecidableEq A] [DecidableEq B]
    (na : A → List A) (nb : B → List B) (f : A → B) (good : A → Prop) (safe : ℕ → A → Prop)
    (inj : ∀ {u v}, good u → good v → f u = f v → u = v)
    (nextGood : ∀ {u v}, good u → v ∈ na u → good v)
    (nextSafe : ∀ {d u v}, good u → safe (d+1) u → v ∈ na u → safe d v)
    (nl : ∀ {d u}, good u → safe (d+1) u → nb (f u) = (na u).map f)
    (d : ℕ) (u : A) (del : List A) (hu : good u) (hs : safe d u) (hd : ∀ w ∈ del, good w) :
    series nb (f u) (del.map f) d = series na u del d := by
  induction d generalizing u del with
  | zero => rfl
  | succ d ih =>
    have incl (y) (hy : y ∈ na u) : (del.map f).contains (f y) = del.contains y := by
      rw [List.contains_eq_mem,List.contains_eq_mem]
      congr 1
      apply propext
      simp only [List.mem_map]
      exact ⟨fun ⟨w,hw,he⟩ => (inj (hd w hw) (nextGood hu hy) he) ▸ hw,
        fun h => ⟨y,h,rfl⟩⟩
    have hf : ((na u).map f).filter (fun y => !((del.map f).contains y)) =
        ((na u).filter fun y => !(del.contains y)).map f := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro y hy
      exact congrArg Bool.not (incl y hy)
    simp only [series,nl hu hs,hf,List.foldl_map]
    congr 2
    apply foldSame
    intro y hy acc
    have hy' := (List.mem_filter.mp hy).1
    have hdel : ∀ w ∈ u::del, good w := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl|h
      exact hu
      exact hd _ h
    simp only [← List.map_cons]
    rw [ih y (u::del) (nextGood hu hy') (nextSafe hu hs hy') hdel]

private structure Cell where
  dn : Bool
  a : ℕ
  b : ℕ
  c : ℕ
deriving DecidableEq

private def localNbr : Cell → List Cell
  | ⟨true,a,b,c⟩ => [⟨false,a,b,c+1⟩,⟨false,a+1,b,c⟩,⟨false,a,b+1,c⟩]
  | ⟨false,a,b,c⟩ =>
    (if 0<c then [⟨true,a,b,c-1⟩] else []) ++
    (if 0<a then [⟨true,a-1,b,c⟩] else []) ++
    (if 0<b then [⟨true,a,b-1,c⟩] else [])

private def valid (n : ℕ) (u : Cell) : Prop := u.a+u.b+u.c+(if u.dn then 2 else 1)=n

private def code (n : ℕ) (u : Cell) := 2*(n*u.a+u.b)+(if u.dn then 1 else 0)

private theorem valid_neighbors {n : ℕ} {u v : Cell} (hu : valid n u) (hv : v ∈ localNbr u) :
    valid n v := by
  rcases u with ⟨d,a,b,c⟩
  cases d <;> simp [localNbr] at hv
  · rcases hv with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp_all [valid] <;> omega
  · rcases hv with rfl|rfl|rfl <;> simp_all [valid] <;> omega


private theorem code_inj (n : ℕ) {u v : Cell} (hu : valid n u) (hv : valid n v)
    (he : code n u = code n v) : u = v := by
  rcases u with ⟨d,a,b,c⟩
  rcases v with ⟨e,a',b',c'⟩
  have hd : d=e := by
    cases d <;> cases e <;> simp_all [code] <;> omega
  subst e
  have h : n*a+b=n*a'+b' := by dsimp [code] at he; omega
  have hb : b<n := by cases d <;> simp [valid] at hu <;> omega
  have hb' : b'<n := by cases d <;> simp [valid] at hv <;> omega
  have ha : a=a' := by
    have div := congrArg (· / n) h
    simpa only [Nat.mul_add_div (by omega : 0<n),Nat.div_eq_of_lt hb,Nat.div_eq_of_lt hb',
      Nat.add_zero] using div
  subst a'
  have hib : b=b' := Nat.add_left_cancel h
  subst b'
  have hc : c=c' := by dsimp [valid] at hu hv; omega
  subst c'
  rfl

private theorem code_neighbors (n : ℕ) (u : Cell) (hu : valid n u) :
    neighbors n (code n u) = (localNbr u).map (code n) := by
  rcases u with ⟨d,a,b,c⟩
  have hb : b<n := by cases d <;> simp [valid] at hu <;> omega
  have hn : 0<n := by omega
  have div : (n*a+b)/n=a := by rw [Nat.mul_add_div hn,Nat.div_eq_of_lt hb,Nat.add_zero]
  have remn : (n*a+b)%n=b := by rw [Nat.add_comm, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hb]
  cases d
  · simp only [valid,Bool.false_eq_true,if_false] at hu
    have hbd : a+b+2≤n ↔ 0<c := by omega
    have dbl : (2*(n*a+b))/2=n*a+b := by omega
    have hpred : 0<a → 2*(n*a+b)+1-2*n = 2*(n*(a-1)+b)+1 := by
      intro h
      have hm : n ≤ n*a := by simpa using Nat.mul_le_mul_left n h
      rw [Nat.mul_sub,Nat.mul_one]
      omega
    by_cases ha : 0<a <;> by_cases hy : 0<b <;> by_cases hc : 0<c <;>
      simp [code,neighbors,localNbr,dbl,div,remn,hbd,ha,hy,hc,hpred] <;> omega
  · have hg : (2*(n*a+b)+1)%2=1 := by omega
    have eq : neighbors n (2*(n*a+b)+1) =
        [2*(n*a+b),2*(n*a+b)+2*n,2*(n*a+b)+2] := by
      simp only [neighbors,hg,if_pos, Nat.add_sub_cancel]
    rw [show code n ⟨true,a,b,c⟩=2*(n*a+b)+1 from rfl,eq]
    simp [localNbr,code,Nat.mul_add]; omega

private theorem code_series (n : ℕ) (u : Cell) (hu : valid n u) (d : ℕ) :
    ratio n (code n u) [] d = series localNbr u [] d := by
  rw [← codedSeries]
  exact seriesMap localNbr (neighbors n) (code n) (valid n) (fun _ _ => True)
    (code_inj n) valid_neighbors (fun _ _ _ => trivial) (fun h _ => code_neighbors n _ h)
    d u [] hu trivial (by simp)

private def shift (p q s : ℕ) (u : Cell) : Cell := ⟨u.dn,u.a+p,u.b+q,u.c+s⟩

private theorem shift_inj (p q s : ℕ) : Function.Injective (shift p q s) := by
  rintro ⟨d,a,b,c⟩ ⟨e,a',b',c'⟩ h
  simpa [shift] using h

/-- Number of possible downward steps in an alternating path of length d. -/
private def budget (d : ℕ) (dn : Bool) := (d+(if dn then 0 else 1))/2

private def safe (p q s : ℕ) (d : ℕ) (u : Cell) : Prop :=
  (budget d u.dn ≤ u.a ∨ p=0) ∧ (budget d u.dn ≤ u.b ∨ q=0) ∧
    (budget d u.dn ≤ u.c ∨ s=0)

private theorem safe_next {p q s d : ℕ} {u v : Cell} (h : safe p q s (d+1) u)
    (hv : v ∈ localNbr u) : safe p q s d v := by
  rcases u with ⟨dir,a,b,c⟩
  cases dir <;> simp [localNbr] at hv
  · rcases hv with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [safe,budget] at h ⊢ <;> omega
  · rcases hv with rfl|rfl|rfl <;> simp [safe,budget] at h ⊢ <;> omega

private theorem shift_neighbors (p q s d : ℕ) (u : Cell) (h : safe p q s (d+1) u) :
    localNbr (shift p q s u) = (localNbr u).map (shift p q s) := by
  rcases u with ⟨dir,a,b,c⟩
  cases dir
  · simp [safe,budget] at h
    have hstep (x e : ℕ) (hx : (d+1+1)/2≤x ∨ e=0) :
        (0<x+e ↔ 0<x) ∧ (0<x → x+e-1=x-1+e) := by omega
    obtain ⟨hp,ha'⟩ := hstep a p h.1
    obtain ⟨hq,hb'⟩ := hstep b q h.2.1
    obtain ⟨hs,hc'⟩ := hstep c s h.2.2
    by_cases ha : 0<a <;> by_cases hb : 0<b <;> by_cases hc : 0<c <;>
      simp [localNbr,shift,hp,hq,hs,ha,hb,hc,ha',hb',hc']
  · simp [localNbr,shift,Nat.add_right_comm]

/-- For the six-step deletion calculation one may independently truncate
each downward-root barycentric coordinate at three. The two sides use the
original board sampler with its integer encoding and neighbor order. -/
theorem ratio_clips (a b c : ℕ) :
    ratio (a+b+c+2) (2*((a+b+c+2)*a+b)+1) [] 6 =
      ratio (min a 3+min b 3+min c 3+2)
        (2*((min a 3+min b 3+min c 3+2)*min a 3+min b 3)+1) [] 6 := by
  let z : Cell := ⟨true,min a 3,min b 3,min c 3⟩
  let u : Cell := ⟨true,a,b,c⟩
  let p := a-min a 3
  let q := b-min b 3
  let s := c-min c 3
  have eq : shift p q s z = u := by
    simp only [z,u,p,q,s,shift,Cell.mk.injEq,true_and]
    omega
  have hs : safe p q s 6 z := by
    simp only [safe,budget,z,p,q,s,if_true,Nat.add_zero]
    omega
  have lhs := code_series (a+b+c+2) u (by simp [u,valid]) 6
  have rhs := code_series (min a 3+min b 3+min c 3+2) z (by simp [z,valid]) 6
  change ratio _ (code _ u) [] 6 = ratio _ (code _ z) [] 6
  rw [lhs,rhs,← eq]
  exact seriesMap localNbr localNbr (shift p q s) (fun _ => True) (safe p q s)
    (fun _ _ he => shift_inj p q s he) (fun _ _ => trivial) (fun _ h hy => safe_next h hy)
    (fun _ h => shift_neighbors p q s _ _ h) 6 z [] trivial hs (by simp)

end Lozenge
