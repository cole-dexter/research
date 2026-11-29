/- Co-authors and owners: Cole Dexter and GPT 6.2 Astra. -/
import PalFastMasks
import CertLocal

namespace PalindromeHamiltonian.Certificate

def fastEdge (r dst : CertRow) (e : CertEdge) : Bool :=
  let p := repCode r.c
  let q := repCode dst.c
  let l := affCode e.a e.b e.g
  let u := affCode e.a e.b (penult p e.g)
  (e.a<24 && e.b<24 && e.g<24 && dst.c<4 && dst.k+1 == r.k) &&
  ((l==0 && u==q) || (u==0 && l==q)) &&
  fastMap e.a e.b (clearEnds r.mask p) == dst.mask

theorem fastEdge_ok {r dst : CertRow} {e : CertEdge} (pass : fastEdge r dst e) : checkEdge r dst e := by
  simp only [fastEdge,Bool.and_eq_true,beq_iff_eq] at pass
  obtain ⟨⟨bounds,ends⟩,eq⟩ := pass
  simp only [checkEdge,Bool.and_eq_true,beq_iff_eq]
  refine ⟨⟨bounds,ends⟩,(allCodes_iff _).mpr fun i => ?_⟩
  exact beq_iff_eq.mpr (fastMask_sufficient (of_decide_eq_true bounds.1.1.1.1)
    (of_decide_eq_true bounds.1.1.1.2) eq i)

def fastRow (rows : Nat → CertRow) (edges : Nat → List CertEdge) (idx : Nat) : Bool :=
  let r := rows idx
  let es := edges idx
  trueRow r && if r.k=0 then es.isEmpty && r.val==1 && checkBase r else
    es.map CertEdge.g == choices r &&
    es.all (fun e => e.child < idx && fastEdge r (rows e.child) e) &&
    r.val == (es.map (fun e => (rows e.child).val)).sum

theorem fastRow_ok {rows : Nat → CertRow} {edges : Nat → List CertEdge} {i : Nat}
    (p : fastRow rows edges i) : checkRow rows edges i := by
  by_cases h : (rows i).k=0
  · simpa only [fastRow,checkRow,h,ite_true] using p
  · simp only [fastRow,checkRow,if_neg h,Bool.and_eq_true,List.all_eq_true] at p ⊢
    obtain ⟨v,⟨s,all⟩,sum⟩ := p
    exact ⟨v,⟨s,fun e he => ⟨(all e he).1,fastEdge_ok (all e he).2⟩⟩,sum⟩
end PalindromeHamiltonian.Certificate
