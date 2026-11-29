/- Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
import CertLocal

namespace PalindromeHamiltonian.Certificate

theorem endpoints_ok (r : CertRow) (h : trueRow r) :
    r.c < 4 ∧ 1∈maskSet r.mask ∧ asElem (repCode r.c)∈maskSet r.mask ∧
      1 ≠ asElem (repCode r.c) := by
  simp only [trueRow,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,zero⟩,last⟩ := h
  have hp := (repCode_spec hc).1
  refine ⟨hc,?_,(mem_mask hp).mpr last,?_⟩
  · rw [←asElem_zero]
    exact (mem_mask (by decide : 0<24)).mpr zero
  · rw [←asElem_zero]
    exact mt (asElem_inj (by decide) hp).mp (Ne.symm (repCode_spec hc).2)

theorem base_sound (r : CertRow) (tr : trueRow r) (hk : r.k=0) (hb : checkBase r) : value r = 1 := by
  obtain ⟨hc,_,_,ne⟩ := endpoints_ok r tr
  have hp := (repCode_spec hc).1
  have set : maskSet r.mask = {1,asElem (repCode r.c)} := by
    ext z
    obtain ⟨i,rfl⟩ := element.surjective z
    have b := (allCodes_iff _).mp hb i
    simp only [beq_iff_eq] at b
    rw [←asElem_fin i,mem_mask i.isLt,b,←asElem_zero]
    simp [asElem_inj i.isLt (by decide : 0<24),asElem_inj i.isLt hp]
  simp [value,hk,count,ne,set]

theorem edge_sound (r dst : CertRow) (e : CertEdge) (hc : r.c < 4) (ok : checkEdge r dst e) :
    count (r.k-1) (interior r) (asElem e.g)
      (asElem (repCode r.c)*(asElem e.g)⁻¹) = value dst := by
  simp only [checkEdge,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq, Bool.or_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨ha,hb⟩,hg⟩,hd⟩,hk⟩,ends⟩,all⟩ := ok
  have hp := (repCode_spec hc).1
  have hj := penult_lt hp hg
  have bits i := (allCodes_iff _).mp all i
  simp only [beq_iff_eq] at bits
  have sub := mask_affine hp ha hb bits
  have eq := (count_affine dst.k (asElem e.a) (asElem e.b) (interior r) (asElem e.g)
    (asElem (penult (repCode r.c) e.g))).symm
  change ((interior r).image _) = _ at sub
  rw [sub,←asElem_aff ha hb hg,←asElem_aff ha hb hj] at eq
  rw [←hk,Nat.add_sub_cancel,←asElem_penult hp hg]
  unfold value
  rcases ends with ⟨l,u⟩ | ⟨u,l⟩
  · simpa [l,u,asElem_zero] using eq
  · rw [l,u,asElem_zero] at eq
    exact eq.trans (count_reverse _ _ _ _)

theorem checked_row_values (n : Nat) (rows : Nat → CertRow) (edges : Nat → List CertEdge)
    (passes : ∀ i < n, checkRow rows edges i) : ∀ i < n, (rows i).val = value (rows i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have chk := passes i hi
    simp only [checkRow,Bool.and_eq_true] at chk
    obtain ⟨valid,chk⟩ := chk
    obtain ⟨hc,ends⟩ := endpoints_ok _ valid
    cases h : (rows i).k with
    | zero =>
      rw [if_pos h] at chk
      simp only [Bool.and_eq_true,beq_iff_eq] at chk
      exact chk.1.2.trans (base_sound _ valid h chk.2).symm
    | succ k =>
      simp only [h,Nat.succ_ne_zero,if_false,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
        decide_eq_true_eq] at chk
      obtain ⟨⟨stepList,sub⟩,sum_eq⟩ := chk
      rw [sum_eq]
      calc
        _ = ((edges i).map (fun e => value (rows e.child))).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro e he
          have smaller := (sub e he).1
          exact ih e.child smaller (lt_trans smaller hi)
        _ = value (rows i) := by
          symm
          conv_lhs => unfold value
          rw [h,count_from_one k _ _ ends]
          let F := fun g => count k (interior (rows i)) g (asElem (repCode (rows i).c)*g⁻¹)
          change (∑ g ∈ eligible (interior (rows i)) _, F g) = _
          rw [choice_sum _ hc,←stepList,List.map_map]
          apply congrArg List.sum
          apply List.map_congr_left
          intro e he
          simpa [F,h] using edge_sound _ _ e hc (sub e he).2

#print axioms checked_row_values

end PalindromeHamiltonian.Certificate
