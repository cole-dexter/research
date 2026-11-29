import LozengeCount
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.Nodup

/-! The bipartite honeycomb board in the sampler's coordinates.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace Lozenge

def upCode (n x y : ℕ) := 2*(n*x+y)
def downCode (n x y : ℕ) := upCode n x y + 1

def BoardVertex (n v : ℕ) : Prop :=
  (∃ x y, x+y+1≤n ∧ v=upCode n x y) ∨ (∃ x y, x+y+2≤n ∧ v=downCode n x y)

def ok (n v : ℕ) (D : List ℕ) : Prop := BoardVertex n v ∧ v ∉ D
def next (n v : ℕ) (D : List ℕ) : List ℕ := (neighbors n v).filter fun w => !(D.contains w)
def boardEdges (n : ℕ) : Finset (ℕ×ℕ) :=
  (down n).toFinset.biUnion fun d => (neighbors n d).toFinset.image fun u => (d,u)
def liveEdges (n : ℕ) (D : List ℕ) := (boardEdges n).filter fun e => e.1 ∉ D ∧ e.2 ∉ D

@[simp] theorem mem_boardEdges {n d u : ℕ} :
    (d,u) ∈ boardEdges n ↔ d∈down n ∧ u∈neighbors n d := by
  simp [boardEdges]

@[simp] theorem mem_down {n d : ℕ} :
    d∈down n ↔ ∃ x y, x+y+2≤n ∧ d=downCode n x y := by
  simp only [down,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨x,y,by omega,rfl⟩
  · rintro ⟨x,y,h,rfl⟩
    exact ⟨x,by omega,y,by omega,rfl⟩

private theorem decoded (n x y : ℕ) (hy : y<n) :
    (n*x+y)/n=x ∧ (n*x+y)%n=y := by
  have hn : 0<n := by omega
  rw [Nat.mul_add_div hn,Nat.mul_add_mod,Nat.div_eq_of_lt hy,Nat.mod_eq_of_lt hy,Nat.add_zero]
  exact ⟨rfl,rfl⟩

private theorem up_inj {n a b x y : ℕ} (hb : b<n) (hy : y<n)
    (eq : upCode n a b = upCode n x y) : a=x ∧ b=y := by
  have eq' : n*a+b=n*x+y := by unfold upCode at eq; omega
  have p := decoded n a b hb
  have q := decoded n x y hy
  rw [eq'] at p
  omega

theorem down_nodup (n : ℕ) : (down n).Nodup := by
  unfold down
  apply List.nodup_flatMap.mpr
  constructor
  · intro x _
    apply List.Nodup.map_on _ List.nodup_range
    intro i _ j _ h
    omega
  · apply List.nodup_range.imp_of_mem
    intro x hx a ha hxa
    apply List.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hd
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp hd'
    rw [List.mem_range] at hy hb
    exact hxa (up_inj (by omega) (by omega) (Nat.add_right_cancel eq)).1.symm

private theorem down_nb (n x y : ℕ) :
    neighbors n (downCode n x y) = [upCode n x y,upCode n (x+1) y,upCode n x (y+1)] := by
  simp [neighbors,downCode,upCode,Nat.mul_succ]
  omega

private theorem up_nb (n x y : ℕ) (hy : y<n) :
    neighbors n (upCode n x y) =
      (if x+y+2≤n then [downCode n x y] else []) ++
      (if 0<x then [downCode n (x-1) y] else []) ++
      (if 0<y then [downCode n x (y-1)] else []) := by
  obtain ⟨q,r⟩ := decoded n x y hy
  have i : 2*(n*x+y)/2 = n*x+y := by omega
  have ev : 2*(n*x+y)%2 ≠ 1 := by omega
  have hrow (hx : 0<x) : 2*(n*x+y)+1-2*n = downCode n (x-1) y := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
    simp only [downCode,upCode,Nat.mul_succ,Nat.succ_sub_one]
    omega
  have hcol (yy : 0<y) : 2*(n*x+y)-1 = downCode n x (y-1) := by
    unfold downCode upCode
    omega
  unfold upCode at *
  simp only [neighbors,ev,if_false,i,q,r]
  by_cases hx : 0<x <;> by_cases yy : 0<y <;>
    simp only [hx,yy,if_false,if_true,hrow,hcol,downCode,upCode]

theorem down_up_adj (n x y a b : ℕ) (hd : x+y+2≤n) (hu : a+b+1≤n) :
    upCode n a b ∈ neighbors n (downCode n x y) ↔
    downCode n x y ∈ neighbors n (upCode n a b) := by
  rw [down_nb,up_nb _ _ _ (by omega)]
  simp only [List.mem_cons,List.not_mem_nil,or_false,List.mem_append,List.mem_ite_nil_right]
  constructor
  · rintro (h|h|h)
    · obtain ⟨rfl,rfl⟩ := up_inj (by omega) (by omega) h
      exact Or.inl (Or.inl ⟨hd,rfl⟩)
    · obtain ⟨rfl,rfl⟩ := up_inj (by omega) (by omega) h
      exact Or.inl (Or.inr ⟨by omega,rfl⟩)
    · obtain ⟨rfl,rfl⟩ := up_inj (by omega) (by omega) h
      exact Or.inr ⟨by omega,rfl⟩
  · rintro ((⟨_,h⟩|⟨ha,h⟩)|⟨hb,h⟩)
    · exact Or.inl (Nat.add_right_cancel h).symm
    · have ⟨u,v⟩ := up_inj (by omega) (by omega) (Nat.add_right_cancel h)
      exact Or.inr (Or.inl (by rw [v, show x+1=a by omega]))
    · have ⟨u,v⟩ := up_inj (by omega) (by omega) (Nat.add_right_cancel h)
      exact Or.inr (Or.inr (by rw [u, show y+1=b by omega]))

private theorem up_neighbor_down {n x y w : ℕ} (h : x+y+1≤n)
    (hw : w ∈ neighbors n (upCode n x y)) : w ∈ down n := by
  rw [mem_down]
  rw [up_nb _ _ _ (by omega)] at hw
  simp only [List.mem_append,List.mem_ite_nil_right,List.mem_singleton] at hw
  rcases hw with ((⟨h1,rfl⟩|⟨h1,rfl⟩)|⟨h1,rfl⟩)
  · exact ⟨x,y,h1,rfl⟩
  · exact ⟨x-1,y,by omega,rfl⟩
  · exact ⟨x,y-1,by omega,rfl⟩

private theorem down_neighbor_up {n d w : ℕ} (h : d∈down n) (hw : w∈neighbors n d) :
    ∃ x y, x+y+1≤n ∧ w=upCode n x y := by
  obtain ⟨x,y,h,rfl⟩ := mem_down.mp h
  rw [down_nb] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact ⟨x,y,by omega,rfl⟩
  · exact ⟨x+1,y,by omega,rfl⟩
  · exact ⟨x,y+1,by omega,rfl⟩

theorem board_edge_parity {n d u : ℕ} (h : (d,u) ∈ boardEdges n) : d%2=1 ∧ u%2=0 := by
  obtain ⟨hd,hu⟩ := mem_boardEdges.mp h
  obtain ⟨x,y,_,rfl⟩ := down_neighbor_up hd hu
  obtain ⟨a,b,_,rfl⟩ := mem_down.mp hd
  simp [downCode,upCode]

theorem neighbors_nodup {n v : ℕ} (hn : 2≤n) (h : BoardVertex n v) :
    (neighbors n v).Nodup := by
  rcases h with ⟨x,y,h,rfl⟩|⟨x,y,h,rfl⟩
  · rw [up_nb _ _ _ (by omega)]
    have sep {a b c d : ℕ} (hb : b<n) (hd : d<n)
        (hc : a≠c ∨ b≠d) : downCode n a b ≠ downCode n c d := by
      intro e
      have u := up_inj hb hd (Nat.add_right_cancel e)
      tauto
    by_cases hxy : x+y+2≤n <;> by_cases hx : 0<x <;> by_cases hy : 0<y <;>
      simp [hxy,hx,hy] <;> repeat' constructor
    all_goals apply sep <;> omega
  · rw [down_nb]
    simp [upCode,Nat.mul_succ]
    omega

@[simp] theorem mem_next {n v w : ℕ} {D : List ℕ} :
    w∈next n v D ↔ w∈neighbors n v ∧ w∉D := by simp [next]

theorem next_nodup {n v : ℕ} (hn : 2≤n) {D : List ℕ} (h : ok n v D) :
    (next n v D).Nodup := (neighbors_nodup hn h.1).filter _

theorem next_ok {n v w : ℕ} {D : List ℕ} (h : ok n v D) (hw : w∈next n v D) :
    ok n w (v::D) := by
  obtain ⟨hvw,hwD⟩ := mem_next.mp hw
  rcases h.1 with ⟨x,y,hv,rfl⟩|⟨x,y,hv,rfl⟩
  · have hd := up_neighbor_down hv hvw
    obtain ⟨a,b,ha,rfl⟩ := mem_down.mp hd
    exact ⟨Or.inr ⟨a,b,ha,rfl⟩,fun e => (List.mem_cons.mp e).elim (fun eq => by unfold downCode upCode at eq; omega) hwD⟩
  · have hd := mem_down.mpr ⟨x,y,hv,rfl⟩
    obtain ⟨a,b,ha,rfl⟩ := down_neighbor_up hd hvw
    exact ⟨Or.inl ⟨a,b,ha,rfl⟩,fun e => (List.mem_cons.mp e).elim (fun eq => by unfold downCode upCode at eq; omega) hwD⟩

theorem down_start {n d : ℕ} (h : d∈down n) : ok n d [] := ⟨Or.inr (mem_down.mp h),by simp⟩

theorem left_neighbors {n v w : ℕ} {D : List ℕ} (hv : ok n v D) (hp : v%2=1) :
    w∈next n v D ↔ (v,w)∈liveEdges n D := by
  have hd : v∈down n := by
    rcases hv.1 with ⟨x,y,_,rfl⟩|h
    · simp [upCode] at hp
    · exact mem_down.mpr h
  simp [liveEdges,hd,hv.2]

theorem right_neighbors {n v w : ℕ} {D : List ℕ} (hv : ok n v D) (hp : v%2=0) :
    w∈next n v D ↔ (w,v)∈liveEdges n D := by
  rcases hv.1 with ⟨a,b,hu,rfl⟩|⟨x,y,_,rfl⟩
  · have eq : w∈neighbors n (upCode n a b) ↔ w∈down n ∧ upCode n a b∈neighbors n w := by
      constructor
      · intro h
        have hd := up_neighbor_down hu h
        refine ⟨hd,?_⟩
        obtain ⟨x,y,hx,rfl⟩ := mem_down.mp hd
        exact (down_up_adj _ _ _ _ _ hx hu).mpr h
      · rintro ⟨hd,h⟩
        obtain ⟨x,y,hx,rfl⟩ := mem_down.mp hd
        exact (down_up_adj _ _ _ _ _ hx hu).mp h
    simp [liveEdges,hv.2,eq,and_assoc]
  · simp [downCode,upCode] at hp

end Lozenge
