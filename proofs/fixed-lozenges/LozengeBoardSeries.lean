import LozengeBoard
import LozengeSeries

/-! Matching partition quotients on the actual triangular patch of the honeycomb lattice.
Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
namespace Lozenge
open Finset PowerSeries LozengeMatching

theorem live_left (n v : ℕ) (D : List ℕ) (hp : v%2=1) :
    liveEdges n (v::D) = removeLeft (liveEdges n D) v := by
  ext ⟨a,b⟩
  by_cases h : (a,b) ∈ boardEdges n
  · have hb : b≠v := by have := (board_edge_parity h).2; omega
    simp only [liveEdges,removeLeft,mem_filter,List.mem_cons,not_or,h,true_and]
    tauto
  · simp only [liveEdges,removeLeft,mem_filter,h,false_and]

theorem live_right (n v : ℕ) (D : List ℕ) (hp : v%2=0) :
    liveEdges n (v::D) = removeRight (liveEdges n D) v := by
  ext ⟨a,b⟩
  by_cases h : (a,b) ∈ boardEdges n
  · have ha : a≠v := by have := (board_edge_parity h).1; omega
    simp only [liveEdges,removeRight,mem_filter,List.mem_cons,not_or,h,true_and]
    tauto
  · simp only [liveEdges,removeRight,mem_filter,h,false_and]

private theorem live_both (n d u : ℕ) (D : List ℕ) (hd : d%2=1) (hu : u%2=0) :
    liveEdges n (u::d::D) = removeEnds (liveEdges n D) d u ∧
    liveEdges n (d::u::D) = removeEnds (liveEdges n D) d u := by
  constructor <;> ext ⟨a,b⟩ <;> by_cases h : (a,b)∈boardEdges n
  all_goals first
    | (obtain ⟨h1,h2⟩ := board_edge_parity h
       have h3 : a≠u := by omega
       have h4 : b≠d := by omega
       simp only [liveEdges,removeEnds,mem_filter,List.mem_cons,not_or,h,true_and]
       tauto)
    | simp only [liveEdges,removeEnds,mem_filter,h,false_and]

noncomputable def boardRatio (n v : ℕ) (D : List ℕ) : PowerSeries ℚ :=
  delRatio (liveEdges n (v::D)) (liveEdges n D)

theorem boardRatio_step (n : ℕ) (hn : 2≤n) (v : ℕ) (D : List ℕ) (hv : ok n v D) :
    (1-X*((next n v D).map (fun w => boardRatio n w (v::D))).sum) * boardRatio n v D = 1 := by
  let E := liveEdges n D
  by_cases hp : v%2=1
  · have row : E.filter (fun e => e.1=v) = (next n v D).toFinset.image (fun w => (v,w)) := by
      ext ⟨a,b⟩
      simp only [mem_filter,mem_image,List.mem_toFinset,Prod.mk.injEq]
      constructor
      · rintro ⟨m,h⟩
        subst a
        exact ⟨b,(left_neighbors hv hp).mpr m,rfl,rfl⟩
      · rintro ⟨w,h,ha,hb⟩
        subst a
        subst b
        exact ⟨(left_neighbors hv hp).mp h,rfl⟩
    have sums : (∑ e ∈ E.filter (fun e => e.1=v), delRatio (removeEnds E e.1 e.2) (removeLeft E v)) =
        ((next n v D).map (fun w => boardRatio n w (v::D))).sum := by
      rw [row,Finset.sum_image (fun _ _ _ _ eq => congrArg Prod.snd eq),
        ← List.sum_toFinset _ (next_nodup hn hv)]
      apply sum_congr rfl
      intro w hw
      have edge := (left_neighbors hv hp).mp (List.mem_toFinset.mp hw)
      have pw := (board_edge_parity (mem_filter.mp edge).1).2
      change _ = delRatio (liveEdges n (w::v::D)) (liveEdges n (v::D))
      rw [(live_both n v w D hp pw).1,live_left n v D hp]
    have step := delRatio_left_step E v
    rw [sums] at step
    simpa only [boardRatio,live_left n v D hp] using step
  · have hvp : v%2=0 := by omega
    have row : E.filter (fun e => e.2=v) = (next n v D).toFinset.image (fun w => (w,v)) := by
      ext ⟨a,b⟩
      simp only [mem_filter,mem_image,List.mem_toFinset,Prod.mk.injEq]
      constructor
      · rintro ⟨m,h⟩
        subst b
        exact ⟨a,(right_neighbors hv hvp).mpr m,rfl,rfl⟩
      · rintro ⟨w,h,ha,hb⟩
        subst a
        subst b
        exact ⟨(right_neighbors hv hvp).mp h,rfl⟩
    have sums : (∑ e ∈ E.filter (fun e => e.2=v), delRatio (removeEnds E e.1 e.2) (removeRight E v)) =
        ((next n v D).map (fun w => boardRatio n w (v::D))).sum := by
      rw [row,Finset.sum_image (fun _ _ _ _ eq => congrArg Prod.fst eq),
        ← List.sum_toFinset _ (next_nodup hn hv)]
      apply sum_congr rfl
      intro w hw
      have edge := (right_neighbors hv hvp).mp (List.mem_toFinset.mp hw)
      have pw := (board_edge_parity (mem_filter.mp edge).1).1
      change _ = delRatio (liveEdges n (w::v::D)) (liveEdges n (v::D))
      rw [(live_both n w v D pw hvp).2,live_right n v D hvp]
    have step := delRatio_right_step E v
    rw [sums] at step
    simpa only [boardRatio,live_right n v D hvp] using step

end Lozenge
