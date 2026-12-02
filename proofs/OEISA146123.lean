import OMAStatements.S_oeis_a146123
namespace OMA.A146123Proof
abbrev Ue:=@Fin.ext_iff
abbrev Uf:=@Fin.ext
abbrev Ug:=@Fin.val_mk
abbrev Uh:=@Fin.val_zero
abbrev Ui:=@Fin.val_one
abbrev Uj:=@Fin.val_two
abbrev Uk:=@Fin.sum_univ_three
abbrev Ul:=@Fin.sum_univ_eq_sum_range
abbrev Um:=@Prod.mk.injEq
abbrev Un:=@Prod.ext
abbrev Uo:=@Prod.ext_iff
abbrev Up:=@List.map_map
abbrev Uq:=@List.map_cons
abbrev Ur:=@List.mem_of_mem_filter
abbrev Us:=@List.replicate_succ'
abbrev Ut:=@List.mem_cons_of_mem
abbrev Uu:=@List.mem_cons_self
abbrev Uv:=@List.map_congr_left
abbrev Uw:=@List.sum_cons
abbrev Ux:=@List.foldl_cons
abbrev Uy:=@List.append_assoc
abbrev Uz:=@List.ext_getElem
abbrev U0:=@List.length_ofFn
abbrev U1:=@List.length_map
abbrev U2:=@List.length_range
abbrev U3:=@List.mem_cons
abbrev U4:=@List.not_mem_nil
abbrev U5:=@List.length_append
abbrev U6:=@List.length_replicate
abbrev U7:=@List.length_cons
abbrev U8:=@List.length_nil
abbrev U9:=@List.getElem_ofFn
abbrev VA:=@List.getElem_append
abbrev VB:=@List.getElem_cons
abbrev VC:=@List.getElem_replicate
abbrev VD:=@true_and
abbrev VE:=@and_true
abbrev VF:=@not_false_eq_true
abbrev VG:=@decide_eq_false_iff_not
abbrev VH:=@decide_eq_decide
abbrev VI:=@beq_iff_eq
abbrev VJ:=@if_neg
abbrev VK:=@if_pos
abbrev VL:=@ite_self
abbrev VM:=@le_refl
abbrev VN:=@and_assoc
abbrev VO:=@or_false
abbrev VP:=@and_false
abbrev VQ:=@false_and
abbrev VR:=@and_self
abbrev VU:=@add_zero
abbrev VV:=@zero_add
abbrev VW:=@mul_one
abbrev VX:=@zero_mul
abbrev VY:=@mul_zero
abbrev VZ:=@sub_self
abbrev Va:=@Bool.false_eq_true
abbrev Vb:=@Bool.and_eq_true
abbrev Vc:=@Bool.or_comm
abbrev Vd:=@Bool.or_assoc
abbrev Ve:=@Bool.or_left_comm
abbrev Vf:=@Bool.or_true
abbrev Vg:=@Bool.or_false
abbrev Vh:=@Bool.true_or
abbrev Vi:=@Bool.false_or
abbrev Vj:=@Bool.or_eq_true
abbrev Vk:=@Bool.eq_true_of_not_eq_false
abbrev Vl:=@congrFun
abbrev Vm:=@Function.comp_apply
abbrev Vn:=@Nat.sub_eq
abbrev Vo:=@Nat.add_eq
abbrev Vp:=@Nat.mul_eq
abbrev Vq:=@Nat.cast_zero
abbrev Vr:=@Nat.cast_one
abbrev Vs:=@Nat.cast_sum
abbrev Vt:=@Nat.cast_add
abbrev Vu:=@Nat.add_comm
abbrev Vv:=@Nat.zero_add
abbrev Vw:=@Nat.add_zero
abbrev Vx:=@Nat.add_sub_cancel
abbrev Vy:=@Nat.exists_eq_add_of_le
abbrev Vz:=@Fintype.sum_prod_type
abbrev V1:=@Fintype.card_fin
abbrev V2:=@Fintype.sum_bool
abbrev V3:=@Finset.sum_congr
abbrev V4:=@Finset.mem_filter
abbrev V5:=@Finset.mem_univ
abbrev V6:=@Finset.sum_add_distrib
abbrev V7:=@Finset.mem_insert
abbrev V8:=@Finset.mem_singleton
abbrev V9:=@Finset.mem_product
abbrev WA:=@Finset.sum_insert
abbrev WB:=@Finset.sum_singleton
abbrev WC:=@Finset.sum_comm
abbrev WD:=@Finset.sum_product'
abbrev WE:=@Finset.sum_bij
abbrev WF:=@Finset.sum_filter
abbrev WG:=@Finset.sum_const
abbrev WH:=@Finset.card_filter
abbrev WI:=@Finset.card_eq_zero
abbrev WJ:=@Finset.eq_empty_iff_forall_notMem
abbrev WK:=@Finset.sum_eq_zero
abbrev WL:=@Finset.sum_const_zero
abbrev WM:=@Finset.card_insert_of_notMem
abbrev WN:=@Finset.card_union_of_disjoint
abbrev WO:=@Finset.insert_comm
abbrev WP:=@Finset.mem_union
abbrev WQ:=@Finset.mem_image
abbrev WR:=@Finset.disjoint_left
abbrev WS:=@Finset.mem_sigma
abbrev WT:=@Finset.sum_sub_distrib
abbrev WU:=@Finset.card_pair
abbrev WV:=@Finset.mem_powersetCard
abbrev WW:=@Finset.card_biUnion
abbrev WX:=@Finset.mem_biUnion
abbrev WY:=@Finset.card_singleton
abbrev WZ:=@mul_comm
abbrev Wa:=@mul_assoc
abbrev Wb:=@Finset.single_le_sum
abbrev Wc:=@Finset.card_le_card
abbrev Wd:=@Finset.sum_eq_single
abbrev We:=@true_implies
abbrev Wf:=@false_implies
abbrev Wg:=@mul_add
abbrev Wh:=@le_trans
abbrev Wi:=@Nat.zero_le
abbrev Wj:=@Finset.card_image_of_injective
abbrev Wk:=@Finset.card_bij
abbrev Wl:=@Nat.cast_sub
abbrev Wm:=@Nat.sub_add_cancel
abbrev Wn:=@Nat.le_of_lt
abbrev Wo:=@Nat.choose
abbrev Wp:=@Nat.ble_eq
abbrev Wq:=@Nat.cast_ite
abbrev Wr:=@Nat.mod_lt
abbrev Ws:=@Nat.zero_lt_two
abbrev Wt:=@List.ofFn_succ
abbrev Wu:=@Nat.testBit_and
abbrev Wv:=@Nat.le_induction
abbrev Ww:=@List.range_succ
abbrev Wx:=@List.mem_toFinset
abbrev Wy:=@List.mem_range
abbrev Wz:=@Fin.zero_eta
abbrev W0:=@Fin.mk_one
abbrev W1:=@List.filter_cons
abbrev W2:=@Nat.add_assoc
abbrev W3:=@Nat.testBit_xor
abbrev W4:=@Bool.not_eq_true'
abbrev W5:=@List.foldl_append
abbrev W6:=@Nat.pow_pos
abbrev W7:=@Nat.pow_eq
abbrev W8:=@List.all_eq_true
abbrev W9:=@Int.toNat_of_nonneg
abbrev XA:=@Nat.beq_eq
abbrev XB:=@Bool.toNat_true
abbrev XC:=@List.map_flatMap
abbrev XD:=@Nat.div_one
abbrev XE:=@Nat.div_div_eq_div_mul
abbrev XF:=@Fin.sum_univ_zero
abbrev XG:=@Nat.eq_of_testBit_eq
abbrev XH:=@Bool.true_and
abbrev XI:=@Nat.zero_mul
abbrev XJ:=@Nat.mod_eq_of_lt
abbrev XK:=@Nat.pow_lt_pow_right
abbrev XL:=@Bool.toNat_false
abbrev XM:=@List.map_append
abbrev XN:=@List.flatMap_congr
abbrev XO:=@Bool.and_false
abbrev XP:=@Nat.zero_div
abbrev XQ:=@Nat.zero_mod
abbrev XR:=@List.ofFn_zero
abbrev XS:=@List.sum_toFinset
abbrev XT:=@Fintype.card_subtype
abbrev XU:=@Nat.testBit_eq_decide_div_mod_eq
abbrev XV:=@Nat.zero_testBit
abbrev XW:=@List.length_singleton
abbrev XX:=@Bool.eq_iff_iff
abbrev XY:=@Function.comp_def
abbrev XZ:=@Nat.lt_of_le_of_lt
abbrev Xa:=@List.cons_append
abbrev Xb:=@List.map_singleton
open OMA.S_oeis_a146123
section
open Finset
lemma mf{α:Type*} [Fintype α] {p:α->Prop} [DecidablePred p] {x:α}:x∈univ.filter p↔p x:=by simp
lemma mp{α:Type*} {s:Finset α} {p:α->Prop} [DecidablePred p] {x:α} (h:x∈s.filter p):x∈s/\p x:=mem_filter.mp h
lemma mpr{α:Type*} {s:Finset α} {p:α->Prop} [DecidablePred p] {x:α} (h:x∈s/\p x):x∈s.filter p:=mem_filter.mpr h
lemma Gh{α:Type*} [DecidableEq α] {x a:α} {s:Finset α}:x∈insert a s↔x=a\/x∈s:=V7
lemma Gi{α:Type*} {x a:α}:x∈({a}:Finset α)↔x=a:=V8
def Pg(n:ℕ) (x:Fin n->Fin n->Bool):Prop :=
 BlockSums (n-3) 4 (λ i j=>(x i j).toNat) /\
  ∀p:Fin n×Fin n,∃q,Adj p q/\x q.1 q.2=x p.1 p.2
lemma PM{n:ℕ} (E:5<=n) {x:Fin n->Fin n->ℕ} (D:BlockSums (n-3) 4 x) (i j:Fin n):x i j<=4:=by
 let r:=min i.1 3;let c:=min j.1 3;have C:=D r c (by omega) (by omega)
 have A:(i,j)∈univ.filter (λ p:Fin n×Fin n =>
   r<=p.1.1/\p.1.1 < r+(n-3)/\c<=p.2.1/\p.2.1 < c+(n-3)):=by
  simp only[mf];refine⟨?_,?_,?_,?_⟩<;>omega
 have B:=Wb (f:=λ p:Fin n×Fin n=>x p.1 p.2) (λ _ _=>Wi _) A;dsimp only at B;omega
lemma Lt{n:ℕ} (R:5<=n) {x:Fin n->Fin n->ℕ} (N:∀i j,IsSquare (x i j)) (L:BlockSums (n-3) 4 x) (I:∀p:Fin n×Fin n,∃q,Adj p q/\x q.1 q.2=x p.1 p.2) (i j:Fin n):x i j<=1:=by
 have Q:=PM R L i j;rcases N i j with⟨k,P⟩;by_contra hgt;have D:x i j=4:=by have:k=2:=(by nlinarith);rw[P,this]
 rcases I (i,j) with⟨q,A,E⟩;have M:x q.1 q.2=4:=by rw[E,D]
 have J:(i,j)≠q:=by rintro rfl;rcases A with⟨_,h | h⟩ | ⟨_,h | h⟩<;>omega
 let r:=min (min i.1 q.1.1) 3;let c:=min (min j.1 q.2.1) 3;have F:=L r c (by omega) (by omega)
 have B:(i.1=q.1.1/\(j.1+1=q.2.1\/q.2.1+1=j.1)) \/
   (j.1=q.2.1/\(i.1+1=q.1.1\/q.1.1+1=i.1)):=by
  rcases A with⟨G,H⟩ | ⟨G,H⟩;exact Or.inl ⟨congrArg Fin.val G,H⟩;exact Or.inr ⟨congrArg Fin.val G,H⟩
 have C:({(i,j),q}:Finset (Fin n×Fin n)) ⊆ univ.filter (λ p:Fin n×Fin n =>
   r<=p.1.1/\p.1.1 < r+(n-3)/\c<=p.2.1/\p.2.1 < c+(n-3)):=by
  intro p K;simp only[Gh,Gi]at K;simp only[mf];rcases K with rfl | rfl<;>(try dsimp)<;>(rcases B with⟨_,_ | _⟩ | ⟨_,_ | _⟩<;>refine⟨?_,?_,?_,?_⟩<;>omega)
 have O:=sum_le_sum_of_subset (f:=λ p:Fin n×Fin n=>x p.1 p.2) C;rw[sum_pair J,D,M,F]at O;omega
open Classical in
lemma IR{n:ℕ} (E:5<=n): a n=Fintype.card {x:Fin n->Fin n->Bool // Pg n x}:=by
 unfold a;rw[<-Nat.card_eq_fintype_card];apply Nat.card_congr
 refine⟨λ⟨x,D,C,A⟩=>⟨λ i j=>decide (x i j=1),?_,λ p=>let ⟨q,B,h2⟩:=A p;⟨q,B,by simp[h2]⟩⟩,
   λ⟨x,C,A⟩=>⟨λ i j=>(x i j).toNat,λ i j=>by cases F:x i j;exact⟨0,by simp[F]⟩;exact⟨1,by simp[F]⟩,
    C,λ p=>let ⟨q,B,h2⟩:=A p;⟨q,B,by simp[h2]⟩⟩,?_,?_⟩
 · have G:(λ i j=>(decide (x i j=1)).toNat)=x:=by
    funext i j;have:=Lt E D C A i j;by_cases B:x i j=1;simp[B];simp[B];omega
   simpa[G] using C
 · rintro⟨x,D,C,A⟩;apply Subtype.ext;funext i j
   have:=Lt E D C A i j;by_cases B:x i j=1;simp[B];simp[B];omega
 · rintro⟨x,_,_⟩;apply Subtype.ext;funext i j;cases x i j<;>simp
open Classical in
lemma Sm:a 5=1:=by
 rw[IR (by omega)]
 have A:∀r c:ℕ,r<=3->c<=3->(univ.filter (λ p:Fin 5×Fin 5 =>
   r<=p.1.1/\p.1.1 < r+2/\c<=p.2.1/\p.2.1 < c+2)).card=4:=by
  intro r c C E;interval_cases r<;>interval_cases c<;>decide
 have F:Pg 5 (λ _ _=>true):=⟨λ r c C E=>by
   simpa using (show ∑_p∈univ.filter (λ p:Fin 5×Fin 5 =>
    r<=p.1.1/\p.1.1 < r+2/\c<=p.2.1/\p.2.1 < c+2),(1:ℕ)=4 by
    rw[WG,smul_eq_mul,VW,A r c (by omega) (by omega)]),
  λ⟨i,j⟩=>if hi:i.1=0 then ⟨(⟨1,by omega⟩,j),Or.inr ⟨rfl,Or.inl (by dsimp;omega)⟩,rfl⟩
   else ⟨(⟨i.1-1,by omega⟩,j),Or.inr ⟨rfl,Or.inr (by dsimp;omega)⟩,rfl⟩⟩
 refine Fintype.card_eq_one_iff.mpr ⟨⟨λ _ _=>true,F⟩,λ⟨x,hb,_⟩=>Subtype.ext (funext λ i=>funext λ j=>?_)⟩;let r:=min i.1 3;let c:=min j.1 3;let S:=univ.filter (λ p:Fin 5×Fin 5=>r<=p.1.1/\p.1.1 < r+2/\c<=p.2.1/\p.2.1 < c+2);have D : ∑p∈S,(x p.1 p.2).toNat=4:=hb r c (by omega) (by omega);by_contra hne
 have B : ∑p∈S,(x p.1 p.2).toNat < ∑_p∈S,(1:ℕ):=sum_lt_sum (λ p _=>by cases x p.1 p.2<;>simp)
  ⟨(i,j),by simp only[S,mf];refine⟨?_,?_,?_,?_⟩<;>omega,by cases G:x i j;simp;exact (hne G).elim⟩
 rw[WG,smul_eq_mul,VW,A r c (Nat.min_le_right _ _) (Nat.min_le_right _ _)]at B;omega
def Ce{h w:ℕ} (p q:Fin h×Fin w):Prop :=
 (p.1=q.1/\(p.2.1+1=q.2.1\/q.2.1+1=p.2.1)) \/
  (p.2=q.2/\(p.1.1+1=q.1.1\/q.1.1+1=p.1.1))
def FS(A B:ℕ) (g:Fin (6+A)->Fin (6+B)->Bool):Prop :=
 ∀r c:ℕ,r<=3->c<=3 ->
  ∑p∈univ.filter (λ p:Fin (6+A)×Fin (6+B) =>
   r<=p.1.1/\p.1.1 < r+(3+A)/\c<=p.2.1/\p.2.1 < c+(3+B)),
   (g p.1 p.2).toNat=4
def Mo(A B:ℕ) (g:Fin (6+A)->Fin (6+B)->Bool):Prop :=
 ∀p:Fin (6+A)×Fin (6+B),∃q,Ce p q/\g q.1 q.2=g p.1 p.2
def DR(A B:ℕ) (g:Fin (6+A)->Fin (6+B)->Bool):Prop :=
 FS A B g/\Mo A B g
open Classical in
lemma J9(m:ℕ): a (6+m)=Fintype.card {g:Fin (6+m)->Fin (6+m)->Bool // DR m m g}:=by
 rw[IR (by omega)]
 refine Fintype.card_congr ⟨λ⟨x,hb,h⟩=>⟨x,λ r c A B=>by simpa[show 6+m-3=3+m by omega] using hb r c (by omega) (by omega),h⟩,
  λ⟨x,hb,h⟩=>⟨x,λ r c A B=>by simpa[show 6+m-3=3+m by omega] using hb r c (by omega) (by omega),h⟩,
  λ⟨_,_,_⟩=>rfl,λ⟨_,_,_⟩=>rfl⟩
def Fl{A B:ℕ} (g:Fin (6+A)->Fin (6+B)->Bool): Fin (6+B)->Fin (6+A)->Bool:=λ i j=>g j i
lemma GG{C D:ℕ} {g:Fin (6+C)->Fin (6+D)->Bool} (G:FS C D g):FS D C (Fl g):=λ r c E F=>by
 rw[<-G c r F E];exact WE (λ p _=>(p.2,p.1))
  (λ p A=>by simp only[mf]at A ⊢;exact⟨A.2.2.1,A.2.2.2,A.1,A.2.1⟩)
  (λ _ _ _ _ e=>Un (congrArg Prod.snd e) (congrArg Prod.fst e))
  (λ q B=>by simp only[mf]at B;exact⟨(q.2,q.1),by simp[B.1,B.2.1,B.2.2.1,B.2.2.2],rfl⟩) (λ _ _=>rfl)
lemma NQ{A B:ℕ} (g:Fin (6+A)->Fin (6+B)->Bool): DR B A (Fl g)↔DR A B g:=by
 have f:∀ {a b:ℕ} (h:Fin (6+a)->Fin (6+b)->Bool),DR a b h->DR b a (Fl h):=
  λ _ ⟨hb,hn⟩=>⟨GG hb,λ⟨i,j⟩=>let ⟨⟨q1,q2⟩,ha,hq⟩:=hn (j,i);⟨(q2,q1),ha.elim Or.inr Or.inl,hq⟩⟩
 exact⟨λ h=>f (Fl g) h,f g⟩
def DM{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool) (r c:Fin 3):Bool:=g ⟨r.1,by omega⟩ ⟨c.1,by omega⟩
def DX{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool) (r c:Fin 3):Bool:=g ⟨r.1,by omega⟩ ⟨3+m+c.1,by omega⟩
def DV{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool) (r c:Fin 3):Bool:=g ⟨3+m+r.1,by omega⟩ ⟨c.1,by omega⟩
def Dg{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool) (r c:Fin 3):Bool:=g ⟨3+m+r.1,by omega⟩ ⟨3+m+c.1,by omega⟩
def DY{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool) (r:Fin 3) (j:Fin m):Bool:=g ⟨r.1,by omega⟩ ⟨3+j.1,by omega⟩
def D4{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool) (r:Fin 3) (j:Fin m):Bool:=g ⟨3+m+r.1,by omega⟩ ⟨3+j.1,by omega⟩
def Dr{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool) (i:Fin m) (c:Fin 3):Bool:=g ⟨3+i.1,by omega⟩ ⟨c.1,by omega⟩
def Eg{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool) (i:Fin m) (c:Fin 3):Bool:=g ⟨3+i.1,by omega⟩ ⟨3+m+c.1,by omega⟩
def CB{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool) (i j:Fin m):Bool:=g ⟨3+i.1,by omega⟩ ⟨3+j.1,by omega⟩
def By{h w:ℕ} (M:Fin h->Fin w->Bool):ℕ :=
 ∑i:Fin h,∑j:Fin w,(M i j).toNat
lemma JB{h w:ℕ} (M:Fin h->Fin w->Bool): By M=0↔∀i j,M i j=false:=by simp only[By,sum_eq_zero_iff,V5,forall_true_left,Bool.toNat_eq_zero]
lemma Ds{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool) (r c:ℕ) (A:r<=3) (B:c<=3): ∑p∈univ.filter (λ p:Fin (6+m)×Fin (6+m) => r<=p.1.1/\p.1.1 < r+(3+m)/\c<=p.2.1/\p.2.1 < c+(3+m)), (g p.1 p.2).toNat = ∑i∈univ.filter (λ i:Fin (6+m)=>r<=i.1/\i.1 < r+(3+m)), ∑j∈univ.filter (λ j:Fin (6+m)=>c<=j.1/\j.1 < c+(3+m)), (g i j).toNat:=by let _:=A;let _:=B;rw[<-WD];congr 1;ext ⟨i,j⟩;simp[VN]
lemma Ld{N a b c:ℕ} (h:a+b+c<=N) (f:Fin N->ℕ): ∑i∈univ.filter (λ i:Fin N=>a<=i.1/\i.1 < a+b+c),f i = (∑r:Fin b,f ⟨a+r.1,by omega⟩)+(∑i:Fin c,f ⟨a+b+i.1,by omega⟩):=by
 have F:Disjoint (univ.image (λ r:Fin b=>(⟨a+r.1,by omega⟩:Fin N))) (univ.image (λ i:Fin c=>(⟨a+b+i.1,by omega⟩:Fin N))):=by rw[WR];intro x C B;simp only[WQ,V5,VD]at C B;rcases C with⟨r,rfl⟩;rcases B with⟨i,E⟩;have:=congrArg Fin.val E;dsimp at this;omega
 have D:univ.filter (λ i:Fin N=>a<=i.1/\i.1 < a+b+c) =
   univ.image (λ r:Fin b=>(⟨a+r.1,by omega⟩:Fin N)) ∪ univ.image (λ i:Fin c=>(⟨a+b+i.1,by omega⟩:Fin N)):=by
  ext x;simp only[mf,WP,WQ,V5,VD]
  exact⟨λ⟨C,B⟩=>if hlt:x.1 < a+b then Or.inl ⟨⟨x.1-a,by omega⟩,Uf (by dsimp;omega)⟩ else Or.inr ⟨⟨x.1-(a+b),by omega⟩,Uf (by dsimp;omega)⟩,
   λ A=>by rcases A with⟨r,rfl⟩ | ⟨i,rfl⟩<;>dsimp<;>omega⟩
 rw[D,sum_union F,sum_image (λ _ _ _ _ A=>Uf (by have:=congrArg Fin.val A;dsimp at this;omega)),
  sum_image (λ _ _ _ _ A=>Uf (by have:=congrArg Fin.val A;dsimp at this;omega))]
lemma GK{m:ℕ} (f:Fin (6+m)->ℕ): ∑i∈univ.filter (λ i:Fin (6+m)=>0<=i.1/\i.1<3+m),f i = (∑r:Fin 3,f ⟨r.1,by omega⟩)+(∑i:Fin m,f ⟨3+i.1,by omega⟩):=by simpa using Ld (N:=6+m) (a:=0) (b:=3) (c:=m) (by omega) f
lemma Ko{m:ℕ} (f:Fin (6+m)->ℕ): ∑i∈univ.filter (λ i:Fin (6+m)=>3<=i.1/\i.1<3+(3+m)),f i = (∑i:Fin m,f ⟨3+i.1,by omega⟩)+(∑r:Fin 3,f ⟨3+m+r.1,by omega⟩):=by
 have h:=Ld (N:=6+m) (a:=3) (b:=m) (c:=3) (by omega) f
 convert h using 2;ext i;simp only[mf];omega
lemma HF{m:ℕ} {g:Fin (6+m)->Fin (6+m)->Bool} (A:FS m m g): By (DM g)+By (DY g)+By (Dr g)+By (CB g)=4:=by
 have h:=A 0 0 (by omega) (by omega);rw[Ds g 0 0 (by omega) (by omega)]at h
 simp only[Vv,GK,V6]at h;simp only[By,DM,DY,Dr,CB];omega
lemma Nm{m:ℕ} {g:Fin (6+m)->Fin (6+m)->Bool} (A:FS m m g): By (DY g)+By (DX g)+By (CB g)+By (Eg g)=4:=by
 have h:=A 0 3 (by omega) (by omega);rw[Ds g 0 3 (by omega) (by omega)]at h
 simp only[Vv,GK,Ko,V6]at h;simp only[By,DX,DY,Eg,CB];omega
lemma Nn{m:ℕ} {g:Fin (6+m)->Fin (6+m)->Bool} (A:FS m m g): By (Dr g)+By (CB g)+By (DV g)+By (D4 g)=4:=by
 have h:=A 3 0 (by omega) (by omega);rw[Ds g 3 0 (by omega) (by omega)]at h
 simp only[Vv,GK,Ko,V6]at h;simp only[By,DV,D4,Dr,CB];omega
lemma No{m:ℕ} {g:Fin (6+m)->Fin (6+m)->Bool} (A:FS m m g): By (CB g)+By (Eg g)+By (D4 g)+By (Dg g)=4:=by
 have h:=A 3 3 (by omega) (by omega);rw[Ds g 3 3 (by omega) (by omega)]at h
 simp only[Ko,V6]at h;simp only[By,Dg,D4,Eg,CB];omega
abbrev Gx(m k:ℕ):Finset (Fin (6+m)):=
 univ.filter (λ i:Fin (6+m)=>k<=i.1/\i.1 < k+(3+m))
lemma Fx{m:ℕ} (f:Fin (6+m)->ℕ) (k:ℕ) (D:k<3): (∑i∈Gx m (k+1),f i)+f ⟨k,by omega⟩=(∑i∈Gx m k,f i)+f ⟨3+m+k,by omega⟩:=by
 let A:=univ.filter (λ i:Fin (6+m)=>k+1<=i.1/\i.1 < k+(3+m));have B:Gx m k=insert ⟨k,by omega⟩ A:=by ext i;simp only[Gx,A,mf,V7,Ue];omega
 have C:Gx m (k+1)=insert ⟨3+m+k,by omega⟩ A:=by ext i;simp only[Gx,A,mf,V7,Ue];omega
 rw[B,C,WA (by simp[A];omega),WA (by simp[A])];omega
lemma JF{m:ℕ} {g:Fin (6+m)->Fin (6+m)->Bool} (B:FS m m g) (r:Fin 3): (∑c:Fin 3,(DM g r c).toNat)+(∑j:Fin m,(DY g r j).toNat) = (∑c:Fin 3,(DV g r c).toNat)+(∑j:Fin m,(D4 g r j).toNat):=by
 have E:=B r.1 0 (by omega) (by omega);have D:=B (r.1+1) 0 (by omega) (by omega)
 rw[Ds g r.1 0 (by omega) (by omega)]at E;rw[Ds g (r.1+1) 0 (by omega) (by omega)]at D
 have C:=Fx (λ i=>∑j∈Gx m 0,(g i j).toNat) r.1 r.isLt;dsimp only[Gx]at C;have A : ∑j∈Gx m 0,(g ⟨r.1,by omega⟩ j).toNat = ∑j∈Gx m 0,(g ⟨3+m+r.1,by omega⟩ j).toNat:=by dsimp only[Gx];omega
 simp only[Gx,Vv,GK]at A;simpa[DM,DY,DV,D4] using A
lemma Ec{h w:ℕ} {M:Fin h->Fin w->Bool} (E:By M=1): ∃p:Fin h×Fin w,M p.1 p.2=true/\∀q:Fin h×Fin w,q≠p->M q.1 q.2=false:=by
 have A:(univ.filter (λ p:Fin h×Fin w=>M p.1 p.2=true)).card=1:=by
  rw[card_eq_sum_ones]
  have:By M = ∑p∈univ.filter (λ p:Fin h×Fin w=>M p.1 p.2=true),1:=by simp only[By,<-WD,WF];exact V3 rfl λ p _=>by cases M p.1 p.2<;>simp
  omega
 rcases card_eq_one.mp A with⟨p,D⟩;have B:p∈univ.filter (λ p:Fin h×Fin w=>M p.1 p.2=true):=by rw[D];simp
 refine⟨p,(mp B).2,λ q C=>?_⟩
 by_contra hq;exact C (mem_singleton.mp (D ▸ mpr ⟨V5 _,Vk hq⟩))
lemma Ph{m:ℕ} (hm:2<=m) {g:Fin (6+m)->Fin (6+m)->Bool} (V:DR m m g):By (CB g)≠3:=by
 intro Q;have N:∀(h:Fin (6+m)->Fin (6+m)->Bool) {a b c d:Fin (6+m)},a.1=c.1->b.1=d.1->h a b=h c d:=by intro _ _ _ _ _ C z;rw[Uf C,Uf z]
 have P:∀ {a b} {M:Fin a->Fin b->Bool},By M=0->∀x y,M x y=false:=λ h=>(JB _).mp h
 have H:∀ {h:Fin (6+m)->Fin (6+m)->Bool} {E q2 a b:Fin (6+m)},h E q2=true->a.1=E.1->b.1=q2.1->h a b=false->False:=by intro h _ _ _ _ B D F hf;rw[N h D F,B]at hf;exact Bool.noConfusion hf
 let fV (h:Fin (6+m)->Fin (6+m)->Bool):Fin (6+m)->Fin (6+m)->Bool:=λ i j=>h ⟨5+m-i.1,by omega⟩ j
 have W:∀h,DR m m h->DR m m (fV h):=λ h ⟨z,hn⟩ =>
   ⟨λ r c hr hc=>by
     rw[<-z (3-r) c (by omega) hc]
     exact WE (λ p _=>(⟨5+m-p.1.1,by omega⟩,p.2))
       (λ p hp=>by simp only[mf]at hp ⊢;omega)
       (λ _ _ _ _ e=>Un (Uf (by have:=congrArg (λ x=>x.1.1) e;dsimp at this;omega)) (Prod.ext_iff.mp e).2)
       (λ q B=>by simp only[mf]at B;exact⟨(⟨5+m-q.1.1,by omega⟩,q.2),by simp;omega,Un (Uf (by dsimp;omega)) rfl⟩) (λ _ _=>rfl),
   λ⟨i,j⟩=>by
     rcases hn (⟨5+m-i.1,by omega⟩,j) with⟨⟨E,q2⟩,C,B⟩;simp only[Ce]at C;dsimp only at C B
     refine⟨(⟨5+m-E.1,by omega⟩,q2),?_,(N h (by dsimp;omega) rfl).trans B⟩
     rcases C with⟨D,F⟩ | ⟨F,D | D⟩
     · exact Or.inl ⟨Uf (by have:=congrArg Fin.val D;dsimp at this ⊢;omega),F⟩
     · exact Or.inr ⟨F,Or.inr (by dsimp at D ⊢;omega)⟩
     · exact Or.inr ⟨F,Or.inl (by dsimp at D ⊢;omega)⟩⟩
 have K:∀ {k:ℕ} (f:Fin k->ℕ),∑i:Fin k,f ⟨k-1-i.1,by omega⟩ = ∑i:Fin k,f i:=fun {k} f =>
   WE (λ i _=>(⟨k-1-i.1,by omega⟩:Fin k)) (λ _ _=>V5 _)
     (λ _ _ _ _ h=>Uf (by have:=congrArg Fin.val h;dsimp at this;omega))
     (λ j _=>⟨⟨k-1-j.1,by omega⟩,V5 _,Uf (by dsimp;omega)⟩) (λ _ _=>rfl)
 have v:∀h,By (CB (fV h))=By (CB h):=λ h=>by
   simp only[By,CB,fV];rw[<-K (λ i:Fin m=>∑j:Fin m,(h ⟨3+i.1,by omega⟩ ⟨3+j.1,by omega⟩).toNat)]
   exact V3 rfl λ i _=>V3 rfl λ j _=>congrArg Bool.toNat (N h (by dsimp;omega) rfl)
 have L:∀ {w:ℕ} (h:Fin (6+m)->Fin (6+m)->Bool) (f:Fin w->Fin (6+m)),
     (∑r:Fin 3,∑j:Fin w,(fV h ⟨r.1,by omega⟩ (f j)).toNat) = ∑r:Fin 3,∑j:Fin w,(h ⟨3+m+r.1,by omega⟩ (f j)).toNat:=fun {w} h f=>by
   rw[<-K (λ r:Fin 3=>∑j:Fin w,(h ⟨3+m+r.1,by omega⟩ (f j)).toNat)]
   exact V3 rfl λ r _=>V3 rfl λ j _=>congrArg Bool.toNat (N h (by dsimp;omega) rfl)
 have Y:∀h,DR m m h->By (CB h)=3->By (DM h)=0:=λ h A O=>by
   have o:=HF A.1;by_contra hne;rcases Ec (by omega:By (DM h)=1) with⟨⟨r,c⟩,I,hu⟩
   rcases A.2 (⟨r.1,by omega⟩,⟨c.1,by omega⟩) with⟨⟨E,q2⟩,C,B⟩;simp only[Ce]at C;dsimp only at C B
   have:h ⟨r.1,by omega⟩ ⟨c.1,by omega⟩=true:=I;rw[this]at B
   have AO:E.1<3+m/\q2.1<3+m:=by rcases C with⟨D,_ | _⟩ | ⟨F,_ | _⟩<;>[have:=congrArg Fin.val D;have:=congrArg Fin.val D;have:=congrArg Fin.val F;have:=congrArg Fin.val F]<;>(dsimp at this;omega)
   by_cases D:E.1<3
   · by_cases F:q2.1<3
     · exact H B rfl rfl (hu (⟨E.1,D⟩,⟨q2.1,F⟩) (λ e=>by have:=congrArg (λ x=>x.1.1) e;have:=congrArg (λ x=>x.2.1) e;dsimp at *;rcases C with⟨_,_ | _⟩ | ⟨_,_ | _⟩<;>omega))
     · exact H B rfl (by dsimp;omega) (P (by omega:By (DY h)=0) ⟨E.1,D⟩ ⟨q2.1-3,by omega⟩)
   · by_cases F:q2.1<3
     · exact H B (by dsimp;omega) rfl (P (by omega:By (Dr h)=0) ⟨E.1-3,by omega⟩ ⟨q2.1,F⟩)
     · rcases C with⟨S,_⟩ | ⟨S,_⟩<;>(have:=congrArg Fin.val S;dsimp at this;omega)
 have J:∀h,DR m m h->By (DM h)=0->By (DX h)=0->By (DY h)=1->∀r j,DY h r j=true->r.1=2:=λ h A U T G r j I=>by
   rcases Ec G with⟨⟨r0,j0⟩,_,hu⟩;have AC:(r,j)=(r0,j0):=by by_contra hne;rw[hu _ hne]at I;exact Bool.noConfusion I
   rcases Prod.mk.inj AC with⟨rfl,rfl⟩;by_contra hrne;rcases A.2 (⟨r.1,by omega⟩,⟨3+j.1,by omega⟩) with⟨⟨E,q2⟩,C,B⟩;simp only[Ce]at C;dsimp only at C B
   have:h ⟨r.1,by omega⟩ ⟨3+j.1,by omega⟩=true:=I;rw[this]at B
   have R:E.1<3:=by rcases C with⟨D,_⟩ | ⟨_,_ | _⟩;(have:=congrArg Fin.val D;dsimp at this;omega);omega;omega
   by_cases u:q2.1<3;exact H B rfl rfl (P U ⟨E.1,R⟩ ⟨q2.1,u⟩)
   by_cases AG:q2.1<3+m
   · exact H B rfl (by dsimp;omega) (hu (⟨E.1,R⟩,⟨q2.1-3,by omega⟩) (λ e=>by have:=congrArg (λ x=>x.1.1) e;have:=congrArg (λ x=>x.2.1) e;dsimp at *;rcases C with⟨_,_ | _⟩ | ⟨_,_ | _⟩<;>omega))
   · exact H B rfl (by dsimp;omega) (P T ⟨E.1,R⟩ ⟨q2.1-(3+m),by omega⟩)
 have l:∀h,DR m m h->By (CB h)=3->By (DY h)=1->False:=λ h A O G=>by
   have o:=HF A.1;have AM:=Nm A.1;have AE:=Nn A.1;have AF:=No A.1
   have:By (DM (fV h))=By (DV h):=L h (λ c:Fin 3=>⟨c.1,by omega⟩)
   have:By (DX (fV h))=By (Dg h):=L h (λ c:Fin 3=>⟨3+m+c.1,by omega⟩)
   have:By (DY (fV h))=By (D4 h):=L h (λ j:Fin m=>⟨3+j.1,by omega⟩)
   have n:By (DV h)=0:=by have:=Y _ (W h A) (by rw[v,O]);omega
   rcases Ec G with⟨⟨r,j⟩,I,_⟩;have AD:=J h A (by omega) (by omega) G r j I;have AQ:=JF A.1 ⟨2,by omega⟩
   have Z:∀ {M:Fin 3->Fin 3->Bool},By M=0 -> ∑c:Fin 3,(M ⟨2,by omega⟩ c).toNat=0:=λ S=>WK λ c _=>by rw[P S _ c];rfl
   have:=Z (by omega:By (DM h)=0);have:=Z n
   have:1 <= ∑k:Fin m,(DY h ⟨2,by omega⟩ k).toNat:=by
     have X:=Wb (f:=λ k:Fin m=>(DY h ⟨2,by omega⟩ k).toNat) (λ _ _=>Wi _) (V5 j)
     rw[<-show (⟨2,by omega⟩:Fin 3)=r from Uf AD.symm]at I;rw[I]at X;exact X
   rcases Ec (by omega:By (D4 h)=1) with⟨⟨t,jb⟩,htb,hub⟩
   have AJ:t.1=2:=by
     by_contra hne;have : ∑k:Fin m,(D4 h ⟨2,by omega⟩ k).toNat=0:=WK λ k _=>by rw[hub (⟨2,by omega⟩,k) λ e=>hne (congrArg (λ x=>x.1.1) e).symm];rfl
     omega
   have s:DY (fV h) ⟨2-t.1,by omega⟩ jb=true:=(N h (by dsimp;omega) rfl).trans htb
   have:=J (fV h) (W h A) (by omega) (by omega) (by omega) ⟨2-t.1,by omega⟩ jb s;dsimp at this;omega
 have AP:=HF V.1;have AH:=Y g V Q;rcases (by omega:By (DY g)=1\/By (Dr g)=1) with G | hML1
 · exact l g V Q G
 · exact l (Fl g) ((NQ g).mpr V) (by simp only[By,CB,Fl];rw[WC];exact Q)
     (by simp only[By,DY,Dr,Fl]at hML1 ⊢;rw[WC];exact hML1)
section Section3C
open Classical
lemma DT{h w:ℕ} {p q:Fin h×Fin w} (C:Ce p q):Ce q p:=by rcases C with⟨B,A | A⟩ | ⟨B,A | A⟩;exact Or.inl ⟨B.symm,Or.inr A⟩;exact Or.inl ⟨B.symm,Or.inl A⟩;exact Or.inr ⟨B.symm,Or.inr A⟩;exact Or.inr ⟨B.symm,Or.inl A⟩
lemma Dt{h w:ℕ} (p:Fin h×Fin w):¬Ce p p:=by rintro (⟨_,h | h⟩ | ⟨_,h | h⟩)<;>omega
def GH{h w:ℕ} (p:Fin h×Fin w):Bool:=decide ((p.1.1+p.2.1)%2=0)
lemma GN{h w:ℕ} {p q:Fin h×Fin w} (B:Ce p q):GH p≠GH q:=by simp only[GH,ne_eq,VH];rcases B with⟨A,_ | _⟩ | ⟨A,_ | _⟩<;>(have:=congrArg Fin.val A;omega)
lemma IS{h w:ℕ} {a b c:Fin h×Fin w} (B:Ce a b) (A:Ce b c) (C:Ce c a):False:=by have E:=GN B;have H:=GN A;have G:=GN C;cases I:GH a<;>cases F:GH b<;>cases D:GH c<;>simp_all
noncomputable def Ey(m:ℕ):Finset (Finset (Fin m×Fin m)):=
 univ.filter (λ d=>d.card=2/\∀p∈d,∃q∈d,Ce p q)
lemma FU(m:ℕ) (d:Finset (Fin m×Fin m)): d∈Ey m↔∃p q:Fin m×Fin m,Ce p q/\d = {p,q}:=by
 simp only[Ey,mf];constructor
 · rintro⟨B,D⟩;rcases card_eq_two.mp B with⟨p,q,_,rfl⟩
   rcases D p (by simp) with⟨r,E,C⟩;simp only[Gh,Gi]at E
   rcases E with h | h;exact (Dt p (h ▸ C)).elim;exact⟨p,q,h ▸ C,rfl⟩
 · rintro⟨p,q,A,rfl⟩;refine⟨WU λ h=>Dt p (h ▸ A),λ x F=>?_⟩
   simp only[Gh,Gi]at F;rcases F with rfl | rfl;exact⟨q,by simp,A⟩;exact⟨p,by simp,DT A⟩
lemma PN(m:ℕ) (hm:1<=m): (Ey m).card=2*m*(m-1):=by
 let H:=(univ:Finset (Fin m×Fin (m-1))).image λ p=>({(p.1,⟨p.2.1,by omega⟩),(p.1,⟨p.2.1+1,by omega⟩)}:Finset (Fin m×Fin m))
 let V:=(univ:Finset (Fin (m-1)×Fin m)).image λ p=>({(⟨p.1.1,by omega⟩,p.2),(⟨p.1.1+1,by omega⟩,p.2)}:Finset (Fin m×Fin m))
 have C:∀ {a b c d:Fin m×Fin m},({a,b}:Finset _) = {c,d}->(a=c\/a=d)/\(b=c\/b=d):=fun {a b c d} e =>
  ⟨by simpa using (e ▸ mem_insert_self a {b}:a∈({c,d}:Finset _)),by simpa using (e ▸ mem_insert_of_mem (mem_singleton_self b):b∈({c,d}:Finset _))⟩
 have I:Ey m=H ∪ V:=by
  ext d;rw[FU,WP];constructor
  · rintro⟨⟨D,E⟩,⟨q1,q2⟩,ha,rfl⟩;dsimp only[Ce]at ha
    rcases ha with⟨B,A | A⟩ | ⟨A,B | B⟩
    · left;exact mem_image.mpr ⟨(D,⟨E.1,by omega⟩),V5 _,by simp[B,show (⟨E.1+1,by omega⟩:Fin m)=q2 from Uf A]⟩
    · left;exact mem_image.mpr ⟨(q1,⟨q2.1,by omega⟩),V5 _,by rw[pair_comm];simp[B,show (⟨q2.1+1,by omega⟩:Fin m)=E from Uf A]⟩
    · right;exact mem_image.mpr ⟨(⟨D.1,by omega⟩,E),V5 _,by simp[A,show (⟨D.1+1,by omega⟩:Fin m)=q1 from Uf B]⟩
    · right;exact mem_image.mpr ⟨(⟨q1.1,by omega⟩,q2),V5 _,by rw[pair_comm];simp[A,show (⟨q1.1+1,by omega⟩:Fin m)=D from Uf B]⟩
  · rintro (h | h)<;>simp only[H,V,WQ,V5,VD]at h<;>rcases h with⟨⟨i,j⟩,rfl⟩
    · exact⟨(i,⟨j.1,by omega⟩),(i,⟨j.1+1,by omega⟩),Or.inl ⟨rfl,Or.inl rfl⟩,rfl⟩
    · exact⟨(⟨i.1,by omega⟩,j),(⟨i.1+1,by omega⟩,j),Or.inr ⟨rfl,Or.inl rfl⟩,rfl⟩
 have F:Disjoint H V:=by rw[WR];intro d B A;simp only[H,V,WQ,V5,VD]at B A;rcases B with⟨⟨G,L⟩,rfl⟩;rcases A with⟨⟨N,J⟩,heq⟩;have:=C heq;simp only[Um,Ue]at this;omega
 have K:H.card=m*(m-1):=by rw[Wj];simp;intro ⟨G,L⟩ ⟨N,J⟩ e;dsimp at e;have:=C e;simp only[Um,Ue]at this ⊢;omega
 have M:V.card=(m-1)*m:=by rw[Wj];simp;intro ⟨G,L⟩ ⟨N,J⟩ e;dsimp at e;have:=C e;simp only[Um,Ue]at this ⊢;omega
 rw[I,WN F,K,M];ring
noncomputable def GT(m:ℕ) (p:Fin m×Fin m):Finset (Fin m×Fin m):=
 univ.filter (λ q=>Ce p q)
lemma PO(m:ℕ) (I:2<=m) (p:Fin m×Fin m): (GT m p).card = (if 0 < p.1.1 then 1 else 0)+(if p.1.1+1 < m then 1 else 0) + (if 0 < p.2.1 then 1 else 0)+(if p.2.1+1 < m then 1 else 0):=by
 have F:∀k:Fin m,(univ.filter (λ j:Fin m=>k.1+1=j.1\/j.1+1=k.1)).card=(if 0 < k.1 then 1 else 0)+(if k.1+1 < m then 1 else 0):=λ k=>by
  let A:Finset (Fin m):=if h:0 < k.1 then {⟨k.1-1,by omega⟩} else ∅
  let B:Finset (Fin m):=if h:k.1+1 < m then {⟨k.1+1,h⟩} else ∅
  have E:univ.filter (λ j:Fin m=>k.1+1=j.1\/j.1+1=k.1)=A ∪ B:=by
   ext j;simp only[mf,WP,A,B];constructor
   · rintro (h | h);right;rw[dif_pos (by omega)];simp[h]
     left;rw[dif_pos (by omega)];simp[Ue];omega
   · rintro (h | h)<;>split_ifs at h with h0<;>simp at h;right;subst h;dsimp;omega;left;subst h;rfl
  have G:Disjoint A B:=by rw[WR];intro j D C;simp only[A,B]at D C;split_ifs at D<;>split_ifs at C<;>simp at D C;subst D;have:=congrArg Fin.val C;dsimp at this;omega
  rw[E,WN G];simp only[A,B];split_ifs<;>simp
 let V:=(univ.filter (λ i:Fin m=>p.1.1+1=i.1\/i.1+1=p.1.1)) ×ˢ ({p.2}:Finset (Fin m));let H:=({p.1}:Finset (Fin m)) ×ˢ (univ.filter (λ j:Fin m=>p.2.1+1=j.1\/j.1+1=p.2.1))
 have E:GT m p=V ∪ H:=by ext ⟨i,j⟩;rw[GT,V4];simp only[V5,VD,WP,V,H,V9,V4,V8,Ce];exact⟨λ h=>h.elim (λ⟨a,b⟩=>Or.inr ⟨a.symm,b⟩) (λ⟨a,b⟩=>Or.inl ⟨b,a.symm⟩),λ h=>h.elim (λ⟨a,b⟩=>Or.inr ⟨b.symm,a⟩) (λ⟨a,b⟩=>Or.inl ⟨a.symm,b⟩)⟩
 have G:Disjoint V H:=by rw[WR];rintro⟨i,j⟩ D C;simp only[V,H,V9,mf,V8]at D C;rcases D with⟨_ | _,_⟩<;>(have:=congrArg Fin.val C.1;omega)
 rw[E,WN G,card_product,card_product,WY,WY,VW,one_mul,F p.1,F p.2];omega
lemma Jq(m:ℕ) (hm:2<=m) (f:ℕ->ℕ): ∑p:Fin m×Fin m,f (GT m p).card = 4*f 2+4*(m-2)*f 3+(m-2)*(m-2)*f 4:=by
 have A:(univ.filter (λ j:Fin m=>j.1=0\/j.1=m-1)).card=2:=by
  rw[show univ.filter (λ j:Fin m=>j.1=0\/j.1=m-1) = {⟨0,by omega⟩,⟨m-1,by omega⟩} by ext j;simp[Ue],
   WU λ h=>by have:=congrArg Fin.val h;dsimp at this;omega]
 have D:(univ.filter (λ j:Fin m=>¬(j.1=0\/j.1=m-1))).card=m-2:=by
  have:=card_filter_add_card_filter_not (s:=(univ:Finset (Fin m))) (p:=λ j:Fin m=>j.1=0\/j.1=m-1)
  rw[A,card_univ,V1]at this;omega
 have E:∀a b:ℕ,∑j:Fin m,(if j.1=0\/j.1=m-1 then a else b)=2*a+(m-2)*b:=λ a b=>by
  rw[<-sum_filter_add_sum_filter_not univ (λ j:Fin m=>j.1=0\/j.1=m-1),
   V3 rfl λ j B=>VK (mp B).2,V3 rfl λ j B=>VJ (mp B).2,
   WG,WG,A,D,smul_eq_mul,smul_eq_mul]
 have C:∀p:Fin m×Fin m,f (GT m p).card =
   if p.1.1=0\/p.1.1=m-1 then (if p.2.1=0\/p.2.1=m-1 then f 2 else f 3)
   else (if p.2.1=0\/p.2.1=m-1 then f 3 else f 4):=λ p=>by
  rw[PO m hm p];have I:(if 0 < p.1.1 then 1 else 0)+(if p.1.1+1 < m then 1 else 0)=if p.1.1=0\/p.1.1=m-1 then 1 else 2:=by split_ifs<;>omega
  have H:(if 0 < p.2.1 then 1 else 0)+(if p.2.1+1 < m then 1 else 0)=if p.2.1=0\/p.2.1=m-1 then 1 else 2:=by split_ifs<;>omega
  split_ifs at I H ⊢<;>congr 1<;>omega
 simp_rw[C];rw[Vz]
 have F:∀i:Fin m,(∑j:Fin m,if i.1=0\/i.1=m-1 then (if j.1=0\/j.1=m-1 then f 2 else f 3)
   else (if j.1=0\/j.1=m-1 then f 3 else f 4)) =
   if i.1=0\/i.1=m-1 then 2*f 2+(m-2)*f 3 else 2*f 3+(m-2)*f 4:=λ i=>by
  by_cases G:i.1=0\/i.1=m-1<;>simp only[G,↓reduceIte,E]
 simp_rw[F];rw[E];ring
noncomputable def Ez(m:ℕ):Finset (Finset (Fin m×Fin m)×Finset (Fin m×Fin m)):=
 (Ey m ×ˢ Ey m).filter (λ A=>Disjoint A.1 A.2)
lemma Lu{α:Type*} [DecidableEq α] (s:Finset α): ((s ×ˢ s).filter (λ A=>A.1≠A.2)).card=s.card*(s.card-1):=by
 have D:((s ×ˢ s).filter (λ A=>A.1=A.2)).card=s.card :=
  Wk (λ A _=>A.1) (λ _ h=>(mem_product.mp (mp h).1).1)
   (λ _ E _ F h=>Un h ((mp E).2.symm.trans (h.trans (mp F).2)))
   (λ x C=>⟨(x,x),mpr ⟨mem_product.mpr ⟨C,C⟩,rfl⟩,rfl⟩)
 have B:=card_filter_add_card_filter_not (s:=s ×ˢ s) (p:=λ A=>A.1=A.2);rw[D,card_product]at B;change s.card+((s ×ˢ s).filter (λ A=>A.1≠A.2)).card=s.card*s.card at B;cases h:s.card with | zero=>rw[h]at B;omega | succ k=>rw[h]at B;simp only[Vx];nlinarith
lemma M3(m:ℕ) (hm:2<=m): (Ez m).card+(12*m^2-24*m+8) = 2*m*(m-1)*(2*m*(m-1)-1):=by
 let E:=Ey m;let A:=(E ×ˢ E).filter (λ C=>C.1≠C.2);let G:=A.filter (λ C=>¬Disjoint C.1 C.2)
 have c:(Ez m).card+G.card=A.card:=by
  rw[<-WN (disjoint_left.mpr λ C I F=>by simp only[Ez,G,A,V4]at I F;exact F.2 I.2)]
  congr 1;ext C;simp only[WP,Ez,G,A,V4,V9];constructor
  · rintro (⟨⟨I,F⟩,K⟩ | ⟨⟨L,D⟩,_⟩)
    · refine⟨⟨I,F⟩,λ e=>?_⟩;rw[e]at K
      rcases card_pos.mp (by have:=(mp F).2.1;omega:0 < C.2.card) with⟨x,hx⟩;exact disjoint_left.mp K hx hx
    · exact⟨L,D⟩
  · rintro⟨L,D⟩;by_cases K:Disjoint C.1 C.2;exact Or.inl ⟨L,K⟩;exact Or.inr ⟨⟨L,D⟩,K⟩
 have a:A.card=2*m*(m-1)*(2*m*(m-1)-1):=by rw[Lu,PN m (by omega)]
 have b:G.card=12*m^2-24*m+8:=by
  let T:=(univ:Finset (Fin m×Fin m)).sigma (λ p=>(GT m p ×ˢ GT m p).filter (λ Y=>Y.1≠Y.2))
  have Q:G.card=T.card:=by
    symm;apply Wk (λ x _=>({x.1,x.2.1},{x.1,x.2.2}))
    · rintro⟨p,J,q2⟩ hx;simp only[T,WS,V5,VD,V4,V9,GT]at hx
      simp only[G,A,E,V4,V9,FU];refine⟨⟨⟨⟨p,J,hx.1.1,rfl⟩,⟨p,q2,hx.1.2,rfl⟩⟩,λ e=>?_⟩,λ K=>disjoint_left.mp K (mem_insert_self p _) (mem_insert_self p _)⟩;have B:J∈({p,q2}:Finset _):=by rw[<-e];simp
      simp only[Gh,Gi]at B;rcases B with rfl | rfl;exact Dt _ hx.1.1;exact hx.2 rfl
    · rintro⟨H,R,S⟩ hx1 ⟨p2,a2,b2⟩ hx2 heq
      simp only[T,WS,V5,VD,V4,V9,GT]at hx1 hx2;have P:({H,R}:Finset _) = {p2,a2}:=congrArg Prod.fst heq;have O:({H,S}:Finset _) = {p2,b2}:=congrArg Prod.snd heq
      have g:H=p2:=by
       have Z:H∈({p2,a2}:Finset _):=by rw[<-P];simp
       have X:H∈({p2,b2}:Finset _):=by rw[<-O];simp
       simp only[Gh,Gi]at Z X;rcases Z with rfl | rfl;rfl;rcases X with rfl | e;rfl;exact (hx2.2 e).elim
      subst g;have f:R=a2:=by have B:R∈({H,a2}:Finset _):=(by rw[<-P];simp);simp at B;rcases B with rfl | rfl;exact (Dt _ hx1.1.1).elim;rfl
      have i:S=b2:=by have B:S∈({H,b2}:Finset _):=(by rw[<-O];simp);simp at B;rcases B with rfl | rfl;exact (Dt _ hx1.1.2).elim;rfl
      subst f;subst i;rfl
    · rintro⟨d1,d2⟩ hpr;simp only[G,A,E,V4,V9,FU]at hpr
      rcases hpr with⟨⟨⟨⟨W,U,I,rfl⟩,⟨u2,v2,F,rfl⟩⟩,D⟩,hnd⟩;rcases not_disjoint_iff.mp hnd with⟨p,M,N⟩;simp only[Gh,Gi]at M N;have ⟨J,hq1,hd1⟩:∃J,Ce p J/\({W,U}:Finset _) = {p,J}:=by rcases M with rfl | rfl;exact⟨U,I,rfl⟩;exact⟨W,DT I,pair_comm _ _⟩
      have ⟨q2,hq2,hd2⟩:∃q2,Ce p q2/\({u2,v2}:Finset _) = {p,q2}:=by rcases N with rfl | rfl;exact⟨v2,F,rfl⟩;exact⟨u2,DT F,pair_comm _ _⟩
      refine⟨⟨p,J,q2⟩,?_,Un hd1.symm hd2.symm⟩
      simp only[T,WS,V5,VD,V4,V9,GT];exact⟨⟨hq1,hq2⟩,λ h=>by subst h;exact D (hd1.trans hd2.symm)⟩
  rw[Q,card_sigma];simp_rw[Lu];rw[Jq m hm (λ d=>d*(d-1))];have V:24*m<=12*m^2:=by nlinarith
  zify [hm,V];ring
 omega
noncomputable def GE(m:ℕ):Finset (Finset (Fin m×Fin m)):=
 univ.filter (λ S=>S.card=4/\∀p∈S,∃q∈S,Ce p q)
def Ea(m:ℕ):Finset (Finset (Fin m×Fin m)):=
 (univ:Finset (Fin (m-1)×Fin (m-1))).image (λ p =>
  {(⟨p.1.1,by omega⟩,⟨p.2.1,by omega⟩),(⟨p.1.1,by omega⟩,⟨p.2.1+1,by omega⟩),
   (⟨p.1.1+1,by omega⟩,⟨p.2.1,by omega⟩),(⟨p.1.1+1,by omega⟩,⟨p.2.1+1,by omega⟩)})
noncomputable def Em(m:ℕ):Finset (Finset (Fin m×Fin m)):=
 (GE m).filter (λ S=>∃c∈S,(S.filter (λ q=>Ce c q)).card=3)
lemma Np(m:ℕ) (hm:2<=m): (Ea m).card=(m-1)^2:=by
 rw[Ea,Wj];simp[sq];intro ⟨i1,j1⟩ ⟨i2,j2⟩ heq;dsimp at heq
 have A:∀(a b:Fin (m-1)) (p:Fin m×Fin m),p∈({(⟨a.1,by omega⟩,⟨b.1,by omega⟩),(⟨a.1,by omega⟩,⟨b.1+1,by omega⟩),
   (⟨a.1+1,by omega⟩,⟨b.1,by omega⟩),(⟨a.1+1,by omega⟩,⟨b.1+1,by omega⟩)}:Finset _)->a.1<=p.1.1/\b.1<=p.2.1:=by
  intro a b p B;simp only[Gh,Gi]at B;rcases B with rfl | rfl | rfl | rfl<;>dsimp<;>omega
 have D:=A i2 j2 (⟨i1.1,by omega⟩,⟨j1.1,by omega⟩) (by rw[<-heq];simp)
 have C:=A i1 j1 (⟨i2.1,by omega⟩,⟨j2.1,by omega⟩) (by rw[heq];simp)
 dsimp at D C;simp only[Um,Ue];omega
lemma M4(m:ℕ) (hm:2<=m): (Em m).card=4*(m-1)*(m-2):=by
 let T:=(univ:Finset (Fin m×Fin m)).sigma (λ p=>(GT m p).powersetCard 3)
 have I:(Em m).card=T.card:=by
  symm;apply Wk (λ x _=>insert x.1 x.2)
  · rintro⟨p,A⟩ hx;simp only[T,WS,V5,VD,WV]at hx
    have P:p ∉ A:=λ h=>Dt p (mp (hx.1 h)).2;simp only[Em,GE,V4,V5,VD];refine⟨⟨by rw[WM P,hx.2],λ q C=>?_⟩,p,by simp,?_⟩
    · rcases mem_insert.mp C with rfl | hqA
      · rcases card_pos.mp (by omega:0 < A.card) with⟨r,J⟩;exact⟨r,by simp[J],(mp (hx.1 J)).2⟩
      · exact⟨p,by simp,DT (mp (hx.1 hqA)).2⟩
    · rw[show (insert p A).filter (λ q=>Ce p q)=A by
        ext q;simp only[V4,V7];exact⟨λ⟨h,ha⟩=>h.resolve_left (λ e=>Dt _ (e ▸ ha)),λ h=>⟨Or.inr h,(mp (hx.1 h)).2⟩⟩,hx.2]
  · rintro⟨B,D⟩ hx1 ⟨p2,A2⟩ hx2 heq
    simp only[T,WS,V5,VD,WV]at hx1 hx2;have O:B ∉ D:=λ h=>Dt B (mp (hx1.1 h)).2;have K:p2 ∉ A2:=λ h=>Dt p2 (mp (hx2.1 h)).2
    have H:B=p2:=by
      by_contra hne
      have F:p2∈D:=(mem_insert.mp (by rw[heq];simp:p2∈insert B D)).resolve_left (Ne.symm hne)
      have R:=GN (mp (hx1.1 F)).2
      have G:A2 ⊆ {B}:=λ q C=>by
        rcases mem_insert.mp (by rw[heq];simp[C]:q∈insert B D) with rfl | hqA1;exact mem_singleton_self _
        exfalso;have:=GN (mp (hx1.1 hqA1)).2;have:=GN (mp (hx2.1 C)).2;cases U:GH B<;>cases V:GH p2<;>cases W:GH q<;>simp_all
      have M:=Wc G;simp only[WY,hx2.2]at M;omega
    subst H
    have Q:D=A2:=by
      ext q;exact⟨λ h=>(mem_insert.mp (by rw[<-heq];simp[h]:q∈insert B A2)).resolve_left (λ e=>O (e ▸ h)),
        λ h=>(mem_insert.mp (by rw[heq];simp[h]:q∈insert B D)).resolve_left (λ e=>K (e ▸ h))⟩
    subst Q;rfl
  · intro S L;simp only[Em,GE,V4,V5,VD]at L;rcases L with⟨⟨E,_⟩,c,hcS,hdeg3⟩;let A:=S.filter (λ q=>Ce c q)
    refine⟨⟨c,A⟩,by simp only[T,WS,V5,VD,WV];exact⟨λ q C=>mpr ⟨V5 _,(mp C).2⟩,hdeg3⟩,
      eq_of_subset_of_card_le (λ q C=>by rcases mem_insert.mp C with rfl | h;exact hcS;exact (mp h).1)
        (by rw[WM (λ h=>Dt c (mp h).2),hdeg3,E])⟩
 rw[I,card_sigma];simp_rw[card_powersetCard];rw[Jq m hm (λ d=>Wo d 3)]
 have:Wo 2 3=0/\Wo 3 3=1/\Wo 4 3=4:=⟨rfl,rfl,rfl⟩
 rw[this.1,this.2.1,this.2.2];have N:1<=m:=(by omega);zify [N,hm];ring
lemma FM{h w:ℕ} {p q:Fin h×Fin w} : Ce p q↔(p.1.1=q.1.1/\(p.2.1+1=q.2.1\/q.2.1+1=p.2.1)) \/ (p.2.1=q.2.1/\(p.1.1+1=q.1.1\/q.1.1+1=p.1.1)):=
 ⟨λ h=>h.elim (λ⟨e,s⟩=>Or.inl ⟨congrArg Fin.val e,s⟩) (λ⟨e,s⟩=>Or.inr ⟨congrArg Fin.val e,s⟩),
  λ h=>h.elim (λ⟨e,s⟩=>Or.inl ⟨Uf e,s⟩) (λ⟨e,s⟩=>Or.inr ⟨Uf e,s⟩)⟩
lemma HG{m:ℕ} {S:Finset (Fin m×Fin m)} (L:S∈Ea m) {x:Fin m×Fin m} (N:x∈S):(S.filter (λ q=>Ce x q)).card=2:=by
 simp only[Ea,WQ,V5,VD]at L;rcases L with⟨⟨i,j⟩,rfl⟩;let A:Fin m×Fin m:=(⟨i.1,by omega⟩,⟨j.1,by omega⟩);let u2:Fin m×Fin m:=(⟨i.1,by omega⟩,⟨j.1+1,by omega⟩)
 let C:Fin m×Fin m:=(⟨i.1+1,by omega⟩,⟨j.1,by omega⟩);let B:Fin m×Fin m:=(⟨i.1+1,by omega⟩,⟨j.1+1,by omega⟩)
 have I:A≠B:=λ h=>by have:=congrArg (λ p=>p.1.1) h;dsimp[A,B]at this;omega
 have K:u2≠C:=λ h=>by have:=congrArg (λ p=>p.1.1) h;dsimp[u2,C]at this;omega
 have E:¬Ce A B:=λ h=>by rw[FM]at h;dsimp[A,B]at h;omega
 have D:¬Ce u2 C:=λ h=>by rw[FM]at h;dsimp[u2,C]at h;omega
 have M:Ce A u2:=Or.inl ⟨rfl,Or.inl rfl⟩;have H:Ce A C:=Or.inr ⟨rfl,Or.inl rfl⟩;have G:Ce u2 B:=Or.inr ⟨rfl,Or.inl rfl⟩;have J:Ce C B:=Or.inl ⟨rfl,Or.inl rfl⟩
 have F:∀ {p1 p2 p3 p4:Fin m×Fin m},p2≠p3->Ce p1 p2->Ce p1 p3->¬Ce p1 p4 ->
    (({p1,p2,p3,p4}:Finset _).filter (λ q=>Ce p1 q)).card=2:=fun {p1 p2 p3 p4} hne h2 h3 h4=>by
   rw[show ({p1,p2,p3,p4}:Finset _).filter (λ q=>Ce p1 q) = {p2,p3} by
    ext q;simp only[V4,Gh,Gi]
    exact⟨λ⟨h,ha⟩=>by rcases h with rfl | rfl | rfl | rfl;exact (Dt _ ha).elim;exact Or.inl rfl;exact Or.inr rfl;exact (h4 ha).elim,
     λ h=>by rcases h with rfl | rfl;exact⟨by simp,h2⟩;exact⟨by simp,h3⟩⟩,WU hne]
 change x∈({A,u2,C,B}:Finset _) at N;change (({A,u2,C,B}:Finset _).filter (λ q=>Ce x q)).card=2;simp only[Gh,Gi]at N;rcases N with rfl | rfl | rfl | rfl
 · exact F K M H E
 · rw[show ({A,u2,C,B}:Finset _) = {u2,A,B,C} by rw[WO A u2,pair_comm C B]];exact F I (DT M) G D
 · rw[show ({A,u2,C,B}:Finset _) = {C,A,B,u2} by rw[WO u2 C,WO A C,pair_comm u2 B]];exact F I (DT H) J λ h=>D (DT h)
 · rw[show ({A,u2,C,B}:Finset _) = {B,u2,C,A} by rw[pair_comm C B,WO u2 B,WO A B,WO A u2,pair_comm A C]];exact F K (DT G) (DT J) λ h=>E (DT h)
lemma KA(m:ℕ) (hm:2<=m): Ea m ⊆ GE m:=by
 intro S A;simp only[GE,mf];refine⟨?_,λ p B=>by rcases card_pos.mp (by rw[HG A B];omega) with⟨q,hq⟩;exact⟨q,(mp hq).1,(mp hq).2⟩⟩
 simp only[Ea,WQ,V5,VD]at A;rcases A with⟨⟨i,j⟩,rfl⟩;let a:Fin m×Fin m:=(⟨i.1,by omega⟩,⟨j.1,by omega⟩);let b:Fin m×Fin m:=(⟨i.1,by omega⟩,⟨j.1+1,by omega⟩)
 let c:Fin m×Fin m:=(⟨i.1+1,by omega⟩,⟨j.1,by omega⟩);let d:Fin m×Fin m:=(⟨i.1+1,by omega⟩,⟨j.1+1,by omega⟩)
 change ({a,b,c,d}:Finset _).card=4
 rw[WM (by simp only[Gh,Gi,Uo,Ue,a,b,c,d];omega),
   WM (by simp only[Gh,Gi,Uo,Ue,b,c,d];omega),
   WU (by intro h;have:=congrArg (λ x=>x.2.1) h;dsimp[c,d]at this;omega)]
lemma GU(m:ℕ): Disjoint (Ea m) (Em m):=by rw[WR];intro S A D;rcases (mp D).2 with⟨c,B,C⟩;have:=HG A B;omega
lemma Ic{m:ℕ} {a b c d:Fin m×Fin m} (J:a.1.1=b.1.1) (C:a.2.1+1=b.2.1\/b.2.1+1=a.2.1) (K:a.2.1=c.2.1) (D:a.1.1+1=c.1.1\/c.1.1+1=a.1.1) (E:Ce d b) (G:Ce d c) (F:d≠a): ({a,b,c,d}:Finset (Fin m×Fin m))∈Ea m:=by
 rw[FM]at E G;have H:d.1.1≠a.1.1\/d.2.1≠a.2.1:=by by_contra h;push Not at h;exact F (Un (Uf h.1) (Uf h.2))
 have I:d.1.1=c.1.1/\d.2.1=b.2.1:=by omega
 clear E G F H;simp only[Ea,WQ,V5,VD];refine⟨(⟨min a.1.1 c.1.1,by omega⟩,⟨min a.2.1 b.2.1,by omega⟩),?_⟩
 ext ⟨x,y⟩;simp only[Gh,Gi,Uo,Ue]
 rcases D with D | D<;>rcases C with C | C <;>
  exact⟨λ h=>by rcases h with⟨B,A⟩ | ⟨B,A⟩ | ⟨B,A⟩ | ⟨B,A⟩<;>omega,
   λ h=>by rcases h with⟨B,A⟩ | ⟨B,A⟩ | ⟨B,A⟩ | ⟨B,A⟩<;>omega⟩
lemma M5{m:ℕ} {a b c d:Fin m×Fin m} (J:Ce a b) (I:Ce a c) (D:Ce d b) (F:Ce d c) (H:b≠c) (E:d≠a): ({a,b,c,d}:Finset (Fin m×Fin m))∈Ea m:=by
 have M:=FM.mp J;have N:=FM.mp I;have O:=FM.mp D;have P:=FM.mp F;have L:b.1.1≠c.1.1\/b.2.1≠c.2.1:=by by_contra h;push Not at h;exact H (Un (Uf h.1) (Uf h.2))
 have K:d.1.1≠a.1.1\/d.2.1≠a.2.1:=by by_contra h;push Not at h;exact E (Un (Uf h.1) (Uf h.2))
 rcases M with⟨A,B⟩ | ⟨B,A⟩<;>rcases N with⟨G,C⟩ | ⟨C,G⟩
 · exfalso;omega
 · exact Ic A B C G D F E
 · rw[show ({a,b,c,d}:Finset _) = {a,c,b,d} by rw[WO b c]]
   exact Ic G C B A F D E
 · exfalso;omega
lemma JG{α:Type*} [DecidableEq α] {x y u v:α} (A:x≠u) (B:x≠v): ({x,y}:Finset α) ≠ {u,v}:=λ h=>by
 have C:x∈({u,v}:Finset α):=by rw[<-h];simp
 simp[A,B]at C
lemma Gt{α:Type*} [DecidableEq α] {a b c d:α} (C:a≠c) (B:a≠d) (A:b≠c) (D:b≠d): ({a,b,c,d}:Finset α) \ {a,b} = {c,d}:=by
 ext x;simp only[mem_sdiff,Gh,Gi]
 exact⟨λ⟨h,hn⟩=>by rcases h with rfl | rfl | rfl | rfl<;>simp at hn ⊢,
  λ h=>by rcases h with rfl | rfl<;>simp[C.symm,B.symm,A.symm,D.symm]⟩
lemma NR{α:Type*} [DecidableEq α] (a b c d:α): ({a,b,c,d}:Finset α) = {c,d,a,b}/\({a,b,c,d}:Finset α) = {b,d,a,c} :=
 ⟨by ext x;simp only[Gh,Gi];constructor<;>(rintro (rfl | rfl | rfl | rfl)<;>simp),
  by ext x;simp only[Gh,Gi];constructor<;>(rintro (rfl | rfl | rfl | rfl)<;>simp)⟩
lemma Gd{m:ℕ} {x y:Fin m×Fin m} (h:Ce x y):({x,y}:Finset _)∈Ey m :=
 (FU m _).mpr ⟨x,y,h,rfl⟩
lemma IW{α:Type*} [DecidableEq α] {x y a b c d:α} (B:x∈({a,b,c,d}:Finset α)) (C:y∈({a,b,c,d}:Finset α)): ({x,y}:Finset α) ⊆ {a,b,c,d}:=λ _ A=>by
 rcases mem_insert.mp A with rfl | A;exact B;rwa[mem_singleton.mp A]
lemma Kz{m:ℕ} {a b c d:Fin m×Fin m} {d1:Finset (Fin m×Fin m)} (F:d1∈Ey m) (D:d1 ⊆ {a,b,c,d}) (B:¬Ce a d) (C:¬Ce b c): d1 = {a,b}\/d1 = {c,d}\/d1 = {a,c}\/d1 = {b,d}:=by
 rcases (FU m d1).mp F with⟨u,v,A,rfl⟩;have E:=D (by simp:u∈({u,v}:Finset _));have G:=D (by simp:v∈({u,v}:Finset _))
 simp only[Gh,Gi]at E G;rcases E with rfl | rfl | rfl | rfl<;>rcases G with rfl | rfl | rfl | rfl
 all_goals first
  | exact (Dt _ A).elim | exact (B A).elim | exact (B (DT A)).elim
  | exact (C A).elim | exact (C (DT A)).elim
  | exact Or.inl rfl | exact Or.inl (pair_comm _ _) | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl (pair_comm _ _))
  | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inl (pair_comm _ _)))
  | exact Or.inr (Or.inr (Or.inr rfl)) | exact Or.inr (Or.inr (Or.inr (pair_comm _ _)))
lemma NS{m:ℕ} {S:Finset (Fin m×Fin m)} {a b c d:Fin m×Fin m} (E:S = {a,b,c,d}) (C:a≠b) (H:a≠c) (A:a≠d) (B:b≠c) (J:b≠d) (D:c≠d) (K:Ce a c) (L:Ce d b) (P:¬Ce a d) (R:¬Ce b c) (I:¬Ce d c): ((Ey m).filter (λ d1=>d1 ⊆ S/\S \ d1∈Ey m)).card=2:=by
 have Q:S \ {a,b} = {c,d}:=E ▸ Gt H A B J;have O:S \ {a,c} = {b,d}:=by rw[E,WO b c];exact Gt C A B.symm D
 have U:S \ {b,d} = {a,c}:=by rw[E,(NR a b c d).2];exact Gt C.symm B A.symm D.symm
 have G:({c,d}:Finset _) ∉ Ey m:=by
  rw[FU];rintro⟨x,y,F,N⟩;have W:x∈({c,d}:Finset _):=by rw[N];simp
  have X:y∈({c,d}:Finset _):=by rw[N];simp
  simp only[Gh,Gi]at W X;rcases W with rfl | rfl<;>rcases X with rfl | rfl<;>first | exact Dt _ F | exact I F | exact I (DT F)
 rw[show (Ey m).filter (λ d1=>d1 ⊆ S/\S \ d1∈Ey m) = {{a,c},{b,d}} by
  ext d1;simp only[V4,Gh,Gi];constructor
  · rintro⟨M,T,V⟩
    rcases Kz M (E ▸ T) P R with rfl | rfl | rfl | rfl
    · exact (G (Q ▸ V)).elim
    · exact (G M).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact⟨Gd K,E ▸ IW (by simp) (by simp),O ▸ Gd (DT L)⟩
    · exact⟨Gd (DT L),E ▸ IW (by simp) (by simp),U ▸ Gd K⟩,
  WU (JG C A)]
lemma Kd(m:ℕ) (S:Finset (Fin m×Fin m)) (hS:S∈GE m): ((Ez m).filter (λ R=>R.1 ∪ R.2=S)).card = if S∈Ea m then 4 else if S∈Em m then 0 else 2:=by
 rcases (mp hS).2 with⟨j,AB⟩
 rw[show ((Ez m).filter (λ R=>R.1 ∪ R.2=S)).card=((Ey m).filter (λ d1=>d1 ⊆ S/\(S \ d1)∈Ey m)).card from
   Wk (λ R _=>R.1)
     (λ R AD=>by simp only[V4,Ez,V9]at AD ⊢;rcases AD with⟨⟨⟨Z,t⟩,hd⟩,hu⟩;exact⟨Z,hu ▸ subset_union_left,(by rw[<-hu,union_sdiff_cancel_left hd]:S \ R.1=R.2) ▸ t⟩)
     (λ _ Z _ t e=>by simp only[V4,Ez,V9]at Z t;exact Un e (by rw[<-union_sdiff_cancel_left Z.1.2,Z.2,e,<-t.2,union_sdiff_cancel_left t.1.2]))
     (λ d1 J=>by simp only[V4]at J;exact⟨(d1,S \ d1),by simp only[V4,Ez,V9];exact⟨⟨⟨J.1,J.2.2⟩,disjoint_sdiff⟩,union_sdiff_of_subset J.2.1⟩,rfl⟩)]
 rcases card_pos.mp (by omega:0 < S.card) with⟨a0,Ac⟩
 rcases exists_max_image S (λ p=>(S.filter (λ q=>Ce p q)).card) ⟨a0,Ac⟩ with⟨a,U,w⟩;let L:=S.filter (λ q=>Ce a q);have AX:a ∉ L:=λ h=>Dt a (mp h).2;have Ai:1<=L.card:=by rcases AB a U with⟨q,K,Ab⟩;exact card_pos.mpr ⟨q,mpr ⟨K,Ab⟩⟩
 have Aj:L.card<=3:=by
   have:=Wc (show L ⊆ S.erase a from λ q o=>mem_erase.mpr ⟨λ h=>Dt a (h ▸ (mp o).2),(mp o).1⟩)
   rw[card_erase_of_mem U,j]at this;omega
 by_cases h3:L.card=3
 · have hT:S∈Em m:=mpr ⟨hS,a,U,h3⟩;have Y:S ∉ Ea m:=disjoint_right.mp (GU m) hT;simp only[Y,↓reduceIte,hT];rw[WI,WJ];intro d1 J;simp only[V4,FU]at J;rcases J with⟨⟨u,v,AU,rfl⟩,H,⟨x,y,hxy,hs⟩⟩;have A:insert a L=S:=eq_of_subset_of_card_le (insert_subset U (filter_subset _ _)) (by rw[WM AX,h3,j])
   have n:∀z∈S,z≠a->Ce a z:=λ z hz AY=>(mp ((mem_insert.mp (A.symm ▸ hz)).resolve_left AY)).2;by_cases l:a∈({u,v}:Finset _)
   · have g:x∈S \ {u,v}:=(by rw[hs];simp);have hy:y∈S \ {u,v}:=(by rw[hs];simp)
     exact IS (n x (mem_sdiff.mp g).1 λ h=>(mem_sdiff.mp g).2 (h ▸ l)) hxy (DT (n y (mem_sdiff.mp hy).1 λ h=>(mem_sdiff.mp hy).2 (h ▸ l)))
   · exact IS (n u (H (by simp)) λ h=>l (by simp[h])) AU (DT (n v (H (by simp)) λ h=>l (by simp[h])))
 · have AL:S ∉ Em m:=by simp only[Em,V4,not_and,not_exists];intro _ c W h;have:=w c W;change _<=L.card at this;omega
   by_cases Z:L.card=1
   · have Y:S ∉ Ea m:=λ f=>by have:=HG f U;change L.card=2 at this;omega
     simp only[Y,AL,↓reduceIte];rcases card_eq_one.mp Z with⟨b,hb⟩;have X:b∈L:=(by rw[hb];simp);have AJ:=(mp X).1;have E:=(mp X).2
     have B:a≠b:=λ h=>Dt a (h ▸ E);have H:({a,b}:Finset _) ⊆ S:=λ x g=>by simp at g;rcases g with rfl | rfl<;>assumption
     have AV:(S \ {a,b}).card=2:=by rw[card_sdiff,inter_eq_left.mpr H,j,WU B]
     rcases card_eq_two.mp AV with⟨c,d,AN,AA⟩;have s:c∈S \ {a,b}:=(by rw[AA];simp);have O:d∈S \ {a,b}:=(by rw[AA];simp)
     have W:=(mem_sdiff.mp s).1;have V:=(mem_sdiff.mp O).1;have AK:c≠a:=λ h=>(mem_sdiff.mp s).2 (by simp[h]);have AM:c≠b:=λ h=>(mem_sdiff.mp s).2 (by simp[h])
     have C:d≠a:=λ h=>(mem_sdiff.mp O).2 (by simp[h]);have P:d≠b:=λ h=>(mem_sdiff.mp O).2 (by simp[h])
     have A:S = {a,b,c,d}:=by rw[<-union_sdiff_of_subset H,AA];ext x;simp only[WP,Gh,Gi];exact⟨by rintro ((rfl | rfl) | (rfl | rfl))<;>simp,by rintro (rfl | rfl | rfl | rfl)<;>simp⟩
     have AE:S.filter (λ q=>Ce b q) = {a}:=(eq_of_subset_of_card_le (singleton_subset_iff.mpr (mpr ⟨U,DT E⟩)) (by rw[WY];exact (w b AJ).trans Z.le)).symm
     have G:¬Ce a d:=λ h=>P (mem_singleton.mp (hb ▸ mpr ⟨V,h⟩));have AR:¬Ce a c:=λ h=>AM (mem_singleton.mp (hb ▸ mpr ⟨W,h⟩));have M:¬Ce b c:=λ h=>AK (mem_singleton.mp (AE ▸ mpr ⟨W,h⟩));have AP:¬Ce b d:=λ h=>C (mem_singleton.mp (AE ▸ mpr ⟨V,h⟩))
     have Ae:Ce c d:=by rcases AB c W with⟨q,K,i⟩;rw[A]at K;simp only[Gh,Gi]at K;rcases K with rfl | rfl | rfl | rfl;exact (AR (DT i)).elim;exact (M (DT i)).elim;exact (Dt _ i).elim;exact i
     exact NS (by rw[A,WO b c]) AK.symm B C.symm AM AN P.symm E (DT Ae) G (λ h=>M (DT h)) (λ h=>AP (DT h))
   · rcases card_eq_two.mp (by omega:L.card=2) with⟨b,c,D,AC⟩
     have X:b∈L:=(by rw[AC];simp);have AI:c∈L:=(by rw[AC];simp)
     have AJ:=(mp X).1;have W:=(mp AI).1;have E:=(mp X).2;have T:=(mp AI).2;have B:a≠b:=λ h=>Dt a (h ▸ E);have N:a≠c:=λ h=>Dt a (h ▸ T);have AH:({a,b,c}:Finset _) ⊆ S:=λ x g=>by simp at g;rcases g with rfl | rfl | rfl<;>assumption
     have I:(S \ {a,b,c}).card=1:=by rw[card_sdiff,inter_eq_left.mpr AH,j,WM (by simp[B,N]),WU D]
     rcases card_eq_one.mp I with⟨d,AG⟩;have O:d∈S \ {a,b,c}:=(by rw[AG];simp)
     have V:=(mem_sdiff.mp O).1;have C:d≠a:=λ h=>(mem_sdiff.mp O).2 (by simp[h])
     have P:d≠b:=λ h=>(mem_sdiff.mp O).2 (by simp[h]);have Q:d≠c:=λ h=>(mem_sdiff.mp O).2 (by simp[h])
     have A:S = {a,b,c,d}:=by rw[<-union_sdiff_of_subset AH,AG];ext x;simp
     have G:¬Ce a d:=λ h=>by have:d∈L:=mpr ⟨V,h⟩;rw[AC]at this;simp[P,Q]at this
     have M:¬Ce b c:=λ h=>IS E h (DT T)
     have r:Ce d b\/Ce d c:=by rcases AB d V with⟨q,K,k⟩;rw[A]at K;simp only[Gh,Gi]at K;rcases K with rfl | rfl | rfl | rfl;exact (G (DT k)).elim;exact Or.inl k;exact Or.inr k;exact (Dt _ k).elim
     by_cases F:Ce d b/\Ce d c
     · have f:S∈Ea m:=A ▸ M5 E T F.1 F.2 D C;simp only[f,↓reduceIte];have s1:S \ {a,b} = {c,d}:=A ▸ Gt N C.symm D P.symm;have s2:S \ {c,d} = {a,b}:=by rw[A,(NR a b c d).1];exact Gt N.symm D.symm C P
       have s3:S \ {a,c} = {b,d}:=by rw[A,WO b c];exact Gt B C.symm D.symm Q.symm
       have s4:S \ {b,d} = {a,c}:=by rw[A,(NR a b c d).2];exact Gt B.symm D C Q
       rw[show (Ey m).filter (λ d1=>d1 ⊆ S/\S \ d1∈Ey m) = {{a,b},{c,d},{a,c},{b,d}} by
          ext d1;simp only[V4,Gh,Gi];refine⟨λ⟨J,H,_⟩=>Kz J (A ▸ H) G M,?_⟩;rintro (rfl | rfl | rfl | rfl)
          · exact⟨Gd E,A ▸ IW (by simp) (by simp),s1 ▸ Gd (DT F.2)⟩
          · exact⟨Gd (DT F.2),A ▸ IW (by simp) (by simp),s2 ▸ Gd E⟩
          · exact⟨Gd T,A ▸ IW (by simp) (by simp),s3 ▸ Gd (DT F.1)⟩
          · exact⟨Gd (DT F.1),A ▸ IW (by simp) (by simp),s4 ▸ Gd T⟩,
         WM (by simp only[Gh,Gi];push Not;exact⟨JG N C.symm,λ h=>JG B.symm D (pair_comm a b ▸ h),JG B C.symm⟩),
         WM (by simp only[Gh,Gi];push Not;exact⟨λ h=>JG C Q (pair_comm c d ▸ h),JG D.symm Q.symm⟩),
         WU (JG B C.symm)]
     · have Y:S ∉ Ea m:=λ f=>by
         have AS:=HG f V
         have AF:∀u v,S = {a,u,v,d}->Ce d u->¬Ce d v->False:=λ u v AT AZ AO=>by
          have:S.filter (λ q=>Ce d q) = {u}:=by rw[AT];ext q;simp only[V4,Gh,Gi];exact⟨λ⟨h,o⟩=>by rcases h with rfl | rfl | rfl | rfl;exact (G (DT o)).elim;rfl;exact (AO o).elim;exact (Dt _ o).elim,by rintro rfl;exact⟨by simp,AZ⟩⟩
          rw[this,WY]at AS;omega
         rcases r with hdb' | I;exact AF b c A hdb' λ h=>F ⟨hdb',h⟩;exact AF c b (by rw[A,WO b c]) I λ h=>F ⟨h,I⟩
       simp only[Y,AL,↓reduceIte];rcases r with hdb' | I
       · exact NS A B N C.symm D P.symm Q.symm T hdb' G M λ h=>F ⟨hdb',h⟩
       · exact NS (by rw[A,WO b c]) N B C.symm D.symm Q.symm P.symm E I G (λ h=>M (DT h)) λ h=>F ⟨h,I⟩
lemma Nq(m:ℕ) (hm:2<=m): ((GE m).card:ℤ)=2*(m:ℤ)^4-4*(m:ℤ)^3-2*(m:ℤ)^2+3*(m:ℤ)+3:=by
 have H:∀J∈Ez m,J.1 ∪ J.2∈GE m:=λ J B=>by
  simp only[Ez,Ey,GE,V4,V9,V5,VD]at B ⊢;refine⟨by rw[WN B.2,B.1.1.1,B.1.2.1],λ p U=>?_⟩
  rcases mem_union.mp U with hp1 | hp2
  · rcases B.1.1.2 p hp1 with⟨q,L,N⟩;exact⟨q,mem_union_left _ L,N⟩
  · rcases B.1.2.2 p hp2 with⟨q,L,N⟩;exact⟨q,mem_union_right _ L,N⟩
 have C:=card_eq_sum_card_fiberwise H;rw[V3 rfl (λ S V=>Kd m S V)]at C;have E:=KA m hm;have F:Em m ⊆ GE m:=filter_subset _ _;have G:=GU m
 have I:∀ {A:Finset (Finset (Fin m×Fin m))},A ⊆ GE m -> ∑x∈GE m,(if x∈A then 2 else 0)=2*A.card:=λ h=>by
  rw[<-WF,WG,smul_eq_mul,filter_mem_eq_inter,inter_eq_right.mpr h,WZ]
 have K:=V3 rfl (s₁:=GE m) (λ S _=>show
  (if S∈Ea m then 4 else if S∈Em m then 0 else 2)+(if S∈Em m then 2 else 0)=2+(if S∈Ea m then 2 else 0) by
  by_cases D:S∈Ea m;have M:=disjoint_left.mp G D;simp[D,M]
  by_cases M:S∈Em m<;>simp[D,M])
 rw[V6,V6,I F,I E,WG,smul_eq_mul,WZ]at K;have R:=M3 m hm;have Q:=Np m hm;have W:=M4 m hm;have O:1<=2*m*(m-1):=by nlinarith
 have P:24*m<=12*m^2:=by nlinarith
 have D:(Ez m).card+2*(Em m).card=2*(GE m).card+2*(Ea m).card:=by linarith
 have T:1<=m:=by omega
 zify [T,hm,O,P]at D R Q W;linarith
lemma LJ(m:ℕ) (hm:2<=m): ((univ.filter (λ g:Fin (6+m)->Fin (6+m)->Bool => DR m m g/\By (CB g)=4)).card:ℤ) = 2*(m:ℤ)^4-4*(m:ℤ)^3-2*(m:ℤ)^2+3*(m:ℤ)+3:=by
 let A (i j:Fin (6+m)):Prop:=3<=i.1/\i.1<3+m/\3<=j.1/\j.1<3+m;let F (g:Fin (6+m)->Fin (6+m)->Bool):=univ.filter (λ p:Fin m×Fin m=>CB g p.1 p.2=true)
 have L:∀g:Fin (6+m)->Fin (6+m)->Bool,DR m m g->By (CB g)=4->∀i j,¬A i j->g i j=false:=by
   intro g K k i j D;have AS:=HF K.1;have AV:=Nm K.1;have AU:=Nn K.1;have AW:=No K.1;have H:∀ {a b} (M:Fin a->Fin b->Bool),By M=0->∀x y,M x y=false:=λ _ h=>(JB _).mp h;have I:∀ {a b:Fin (6+m)},a.1=i.1->b.1=j.1->g a b=false->g i j=false:=λ d hb h=>by rwa[Uf d,Uf hb]at h
   by_cases O:i.1<3
   · by_cases J:j.1<3;exact I rfl rfl (H (DM g) (by omega) ⟨i.1,O⟩ ⟨j.1,J⟩)
     by_cases R:j.1<3+m;exact I rfl (by dsimp;omega) (H (DY g) (by omega) ⟨i.1,O⟩ ⟨j.1-3,by omega⟩)
     exact I rfl (by dsimp;omega) (H (DX g) (by omega) ⟨i.1,O⟩ ⟨j.1-(3+m),by omega⟩)
   · by_cases AK:i.1<3+m
     · by_cases J:j.1<3;exact I (by dsimp;omega) rfl (H (Dr g) (by omega) ⟨i.1-3,by omega⟩ ⟨j.1,J⟩)
       by_cases R:j.1<3+m;exact (D ⟨by omega,AK,by omega,R⟩).elim
       exact I (by dsimp;omega) (by dsimp;omega) (H (Eg g) (by omega) ⟨i.1-3,by omega⟩ ⟨j.1-(3+m),by omega⟩)
     · by_cases J:j.1<3;exact I (by dsimp;omega) rfl (H (DV g) (by omega) ⟨i.1-(3+m),by omega⟩ ⟨j.1,J⟩)
       by_cases R:j.1<3+m;exact I (by dsimp;omega) (by dsimp;omega) (H (D4 g) (by omega) ⟨i.1-(3+m),by omega⟩ ⟨j.1-3,by omega⟩)
       exact I (by dsimp;omega) (by dsimp;omega) (H (Dg g) (by omega) ⟨i.1-(3+m),by omega⟩ ⟨j.1-(3+m),by omega⟩)
 rw[<-Nq m hm];congr 1;apply Wk (λ g _=>F g)
 · intro g hg;simp only[mf]at hg;rcases hg with⟨K,k⟩;simp only[GE,F,mf];refine⟨?_,λ p W=>?_⟩
   · rw[card_eq_sum_ones]
     have:By (CB g) = ∑p∈F g,1:=by simp only[By,F,<-WD,WF];exact V3 rfl λ p _=>by cases CB g p.1 p.2<;>simp
     dsimp only[F]at this;omega
   · rcases K.2 (⟨3+p.1.1,by omega⟩,⟨3+p.2.1,by omega⟩) with⟨⟨G,q2⟩,d,Q⟩
     have:g ⟨3+p.1.1,by omega⟩ ⟨3+p.2.1,by omega⟩=true:=W;rw[this]at Q
     have C:A G q2:=by by_contra D;rw[L g K k G q2 D]at Q;exact Bool.noConfusion Q
     dsimp only[A]at C;refine⟨(⟨G.1-3,by omega⟩,⟨q2.1-3,by omega⟩),by simp only[CB];convert Q using 2<;>exact Uf (by dsimp;omega),?_⟩
     rw[FM]at d ⊢;dsimp only at d ⊢;omega
 · intro g1 X t Z AH;simp only[mf]at X Z;funext i j;by_cases C:A i j
   · have N:(⟨i.1-3,by omega⟩,⟨j.1-3,by omega⟩)∈F g1↔(⟨i.1-3,by omega⟩,⟨j.1-3,by omega⟩)∈F t:=by rw[AH]
     simp only[F,mf]at N;simp only[CB,show 3+(i.1-3)=i.1 by omega,show 3+(j.1-3)=j.1 by omega]at N
     exact Bool.eq_iff_iff.mpr N
   · rw[L g1 X.1 X.2 i j C,L t Z.1 Z.2 i j C]
 · intro S hS;simp only[GE,mf]at hS;rcases hS with⟨l,f⟩;let g:Fin (6+m)->Fin (6+m)->Bool:=λ i j=>if h:A i j then decide ((⟨i.1-3,by omega⟩,⟨j.1-3,by omega⟩)∈S) else false
   have P:∀p:Fin m×Fin m,CB g p.1 p.2=decide (p∈S):=λ⟨i,j⟩=>by simp only[CB,g];rw[dif_pos (by simp[A])];congr 1;simp
   refine⟨g,?_,by ext p;simp[F,P p]⟩;simp only[mf];refine⟨⟨λ r c o hc=>?_,λ⟨i,j⟩=>?_⟩,?_⟩
   · let B:=univ.filter (λ p:Fin (6+m)×Fin (6+m)=>r<=p.1.1/\p.1.1 < r+(3+m)/\c<=p.2.1/\p.2.1 < c+(3+m));let M:=S.image (λ p:Fin m×Fin m=>((⟨3+p.1.1,by omega⟩:Fin (6+m)),(⟨3+p.2.1,by omega⟩:Fin (6+m))))
     have z:M ⊆ B:=λ q Q=>by rcases mem_image.mp Q with⟨p,_,rfl⟩;simp only[B,mf];omega
     rw[<-sum_subset z]
     · rw[sum_image (λ _ _ _ _ h=>Un (Uf (by have:=congrArg (λ x=>x.1.1) h;dsimp at this;omega)) (Uf (by have:=congrArg (λ x=>x.2.1) h;dsimp at this;omega))),
         V3 rfl (λ p W=>show (g ⟨3+p.1.1,by omega⟩ ⟨3+p.2.1,by omega⟩).toNat=1 by have:=P p;simp only[CB]at this;rw[this,decide_eq_true W];rfl),
         WG,smul_eq_mul,VW,l]
     · intro q _ v;simp only[g];split_ifs with C
       · simp only[Bool.toNat_eq_zero,VG];exact λ AI=>v (mem_image.mpr ⟨(⟨q.1.1-3,by omega⟩,⟨q.2.1-3,by omega⟩),AI,Un (Uf (by dsimp;omega)) (Uf (by dsimp;omega))⟩)
       · rfl
   · cases E:g i j
     · by_cases C:A i j
       · by_cases h1:g ⟨i.1-1,by omega⟩ j=false;exact⟨(⟨i.1-1,by omega⟩,j),Or.inr ⟨rfl,Or.inr (by dsimp;omega)⟩,h1⟩
         by_cases w:g ⟨i.1+1,by omega⟩ j=false;exact⟨(⟨i.1+1,by omega⟩,j),Or.inr ⟨rfl,Or.inl rfl⟩,w⟩
         by_cases h3:g i ⟨j.1-1,by omega⟩=false;exact⟨(i,⟨j.1-1,by omega⟩),Or.inl ⟨rfl,Or.inr (by dsimp;omega)⟩,h3⟩
         by_cases h4:g i ⟨j.1+1,by omega⟩=false;exact⟨(i,⟨j.1+1,by omega⟩),Or.inl ⟨rfl,Or.inl rfl⟩,h4⟩
         exfalso
         have e:∀(a b:Fin (6+m)),g a b≠false->∃h:A a b,(⟨a.1-3,by omega⟩,⟨b.1-3,by omega⟩)∈S:=λ a b W=>by
           have V:=Vk W;simp only[g]at V;by_cases s:A a b;rw[dif_pos s]at V;exact⟨s,of_decide_eq_true V⟩;rw[dif_neg s]at V;exact Bool.noConfusion V
         rcases e _ _ h1 with⟨n1,m1⟩;rcases e _ _ w with⟨n2,m2⟩;rcases e _ _ h3 with⟨n3,m3⟩;rcases e _ _ h4 with⟨n4,m4⟩;dsimp only[A]at n1 n2 n3 n4;let G:Fin m×Fin m:=(⟨i.1-1-3,by omega⟩,⟨j.1-3,by omega⟩);let q2:Fin m×Fin m:=(⟨i.1+1-3,by omega⟩,⟨j.1-3,by omega⟩)
         let T:Fin m×Fin m:=(⟨i.1-3,by omega⟩,⟨j.1-1-3,by omega⟩);let U:Fin m×Fin m:=(⟨i.1-3,by omega⟩,⟨j.1+1-3,by omega⟩)
         have AD:S = {G,q2,T,U}:=(eq_of_subset_of_card_le
           (λ x hx=>by simp only[Gh,Gi]at hx;rcases hx with rfl | rfl | rfl | rfl<;>assumption)
           (by rw[WM (by simp only[Gh,Gi,Uo,Ue,G,q2,T,U];omega),
            WM (by simp only[Gh,Gi,Uo,Ue,q2,T,U];omega),
            WU (by intro h;have:=congrArg (λ x=>x.2.1) h;dsimp[T,U]at this;omega)];omega)).symm
         rcases f G m1 with⟨r,Y,o⟩;rw[AD]at Y;simp only[Gh,Gi]at Y;rw[FM]at o;rcases Y with rfl | rfl | rfl | rfl<;>(dsimp only[G,q2,T,U]at o;omega)
       · by_cases O:i.1<3\/3+m<=i.1
         · by_cases AT:j.1=0;exact⟨(i,⟨1,by omega⟩),Or.inl ⟨rfl,Or.inl (by dsimp;omega)⟩,by simp only[g];rw[dif_neg (by simp[A])]⟩
           exact⟨(i,⟨j.1-1,by omega⟩),Or.inl ⟨rfl,Or.inr (by dsimp;omega)⟩,by simp only[g];rw[dif_neg (by simp[A];omega)]⟩
         · exact⟨(⟨i.1-1,by omega⟩,j),Or.inr ⟨rfl,Or.inr (by dsimp;omega)⟩,by simp only[g];rw[dif_neg (by simp[A];omega)]⟩
     · have C:A i j:=by by_contra D;simp[g,D]at E
       have u:(⟨i.1-3,by omega⟩,⟨j.1-3,by omega⟩)∈S:=by simp only[g]at E;rw[dif_pos C,decide_eq_true_eq]at E;exact E
       rcases f _ u with⟨q,AE,n⟩
       refine⟨(⟨3+q.1.1,by omega⟩,⟨3+q.2.1,by omega⟩),by rw[FM]at n ⊢;dsimp only at n ⊢;omega,
         by have:=P q;simp only[CB,AE,decide_true]at this;exact this⟩
   · simp only[By,<-WD,univ_product_univ]
     rw[V3 rfl (λ p _=>show (CB g p.1 p.2).toNat=if p∈S then 1 else 0 by rw[P p];by_cases h:p∈S<;>simp[h]),
       <- WF,show univ.filter (λ p=>p∈S)=S by ext p;simp,WG,smul_eq_mul,VW,l]
end Section3C
lemma ON{m:ℕ} {g:Fin (6+m)->Fin (6+m)->Bool} (D:FS m m g) (r c:Fin 3): (DM g r c).toNat+(Dg g r c).toNat=(DX g r c).toNat+(DV g r c).toNat:=by
 have C:∀A ≤ 3,∑j∈Gx m A,(g ⟨r.1,by omega⟩ j).toNat = ∑j∈Gx m A,(g ⟨3+m+r.1,by omega⟩ j).toNat:=λ A B=>by
  have F:=D r.1 A (by omega) B;have E:=D (r.1+1) A (by omega) B
  rw[Ds g r.1 A (by omega) B]at F;rw[Ds g (r.1+1) A (by omega) B]at E
  have:=Fx (λ i=>∑j∈Gx m A,(g i j).toNat) r.1 r.isLt;dsimp only[Gx]at *;omega
 have:=C c.1 (by omega);have:=C (c.1+1) (by omega)
 have:=Fx (λ j=>(g ⟨r.1,by omega⟩ j).toNat) c.1 c.isLt
 have:=Fx (λ j=>(g ⟨3+m+r.1,by omega⟩ j).toNat) c.1 c.isLt
 simp only[DM,DX,DV,Dg];omega
lemma E1{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool): FS m m g↔(∀r c:Fin 3,(DM g r c).toNat+(Dg g r c).toNat=(DX g r c).toNat+(DV g r c).toNat) /\ By (DM g)+By (DY g)+By (Dr g)+By (CB g)=4 /\ (∀r:Fin 3,(∑c:Fin 3,(DM g r c).toNat)+(∑j:Fin m,(DY g r j).toNat) = (∑c:Fin 3,(DV g r c).toNat)+(∑j:Fin m,(D4 g r j).toNat)) /\ (∀c:Fin 3,(∑r:Fin 3,(DM g r c).toNat)+(∑i:Fin m,(Dr g i c).toNat) = (∑r:Fin 3,(DX g r c).toNat)+(∑i:Fin m,(Eg g i c).toNat)):=by
 constructor
 · intro G;refine⟨ON G,HF G,JF G,λ c=>?_⟩;simpa[DM,DX,Dr,Eg,DV,D4,DY,Fl] using JF (GG G) c
 · rintro⟨H,I,K,L⟩
   let B (r c:ℕ):=∑p∈univ.filter (λ p:Fin (6+m)×Fin (6+m)=>r<=p.1.1/\p.1.1 < r+(3+m)/\c<=p.2.1/\p.2.1 < c+(3+m)),(g p.1 p.2).toNat
   have J:B 0 0=4:=by
    simp only[B];rw[Ds g 0 0 (by omega) (by omega)]
    simp only[Vv,GK,V6];simp only[By,DM,DY,Dr,CB]at I;omega
   have E:∀c<3,B 0 (c+1)=B 0 c:=λ c A=>by
    simp only[B];rw[Ds g 0 c (by omega) (by omega),Ds g 0 (c+1) (by omega) (by omega),WC,WC (s:=Gx m 0)]
    have:=Fx (λ j=>∑i∈Gx m 0,(g i j).toNat) c A
    have : ∑i∈Gx m 0,(g i ⟨c,by omega⟩).toNat=(∑r:Fin 3,(DM g r ⟨c,A⟩).toNat) + ∑i:Fin m,(Dr g i ⟨c,A⟩).toNat:=by simp only[Gx,Vv,GK,DM,Dr]
    have : ∑i∈Gx m 0,(g i ⟨3+m+c,by omega⟩).toNat=(∑r:Fin 3,(DX g r ⟨c,A⟩).toNat) + ∑i:Fin m,(Eg g i ⟨c,A⟩).toNat:=by simp only[Gx,Vv,GK,DX,Eg]
    have:=L ⟨c,A⟩;dsimp only[Gx]at *;omega
   have D:∀r c,r<3->c<=3->B (r+1) c=B r c:=λ r c F A=>by
    simp only[B];rw[Ds g r c (by omega) A,Ds g (r+1) c (by omega) A]
    have:=Fx (λ i=>∑j∈Gx m c,(g i j).toNat) r F
    have M:∀C ≤ 3,∑j∈Gx m C,(g ⟨3+m+r,by omega⟩ j).toNat = ∑j∈Gx m C,(g ⟨r,by omega⟩ j).toNat:=by
     intro C;induction C with
     | zero=>intro _;simp only[Gx,Vv,GK];exact (K ⟨r,F⟩).symm
     | succ C ih =>
      intro P;have:=ih (by omega);have:=Fx (λ j=>(g ⟨3+m+r,by omega⟩ j).toNat) C (by omega)
      have:=Fx (λ j=>(g ⟨r,by omega⟩ j).toNat) C (by omega);have O:=H ⟨r,F⟩ ⟨C,by omega⟩;simp only[DM,DX,DV,Dg]at O;omega
    have:=M c A;dsimp only[Gx]at *;omega
   intro r c F A;change B r c=4;have N:B 0 c=4:=by induction c with | zero=>exact J | succ c ih=>rw[E c (by omega),ih (by omega)]
   induction r with | zero=>exact N | succ r ih=>rw[D r c (by omega) A,ih (by omega)]
end
section
open Finset
def EJ(m:ℕ):ℕ:=m%2
def EF(m:ℕ):ℕ:=(m/2)%2
def EK(m:ℕ):ℕ:=(m/4)%2
def EH(m:ℕ):ℕ:=(m/8)%2
def EY(m:ℕ):ℕ:=(m/16)%2
def EI(m:ℕ):ℕ:=(m/32)%2
def EL(m:ℕ):ℕ:=(m/64)%2
def EM(m:ℕ):ℕ:=(m/128)%2
def EN(m:ℕ):ℕ:=(m/256)%2
def C6(m:ℕ):ℕ:=EJ m+EF m+EK m+EH m+EY m+EI m+EL m+EM m+EN m
def FF(m:ℕ):ℕ:=(EJ m+EH m+EL m)+4*(EF m+EY m+EM m)+16*(EK m+EI m+EN m)
def FG(m:ℕ):ℕ:=(EJ m+EF m+EK m)+4*(EH m+EY m+EI m)+16*(EL m+EM m+EN m)
def Id(m:ℕ):Bool :=
 let C:=EJ m;let A:=EF m;let E:=EK m;let B:=EH m;let a4:=EY m;let F:=EI m;let G:=EL m;let D:=EM m
 (Nat.beq C A||Nat.beq C B)&&(Nat.beq A C||Nat.beq A E||Nat.beq A a4) &&
 (Nat.beq B C||Nat.beq B a4||Nat.beq B G)&&(Nat.beq a4 A||Nat.beq a4 B||Nat.beq a4 F||Nat.beq a4 D)
def Fo(m:ℕ):Bool :=
 let F:=EJ m;let A:=EF m;let C:=EK m;let G:=EH m;let a4:=EY m;let B:=EI m;let D:=EM m;let E:=EN m
 (Nat.beq C A||Nat.beq C B)&&(Nat.beq A F||Nat.beq A C||Nat.beq A a4) &&
 (Nat.beq B C||Nat.beq B a4||Nat.beq B E)&&(Nat.beq a4 A||Nat.beq a4 G||Nat.beq a4 B||Nat.beq a4 D)
def Fp(m:ℕ):Bool :=
 let G:=EJ m;let D:=EF m;let B:=EH m;let a4:=EY m;let F:=EI m;let C:=EL m;let A:=EM m;let E:=EN m
 (Nat.beq C B||Nat.beq C A)&&(Nat.beq A C||Nat.beq A E||Nat.beq A a4) &&
 (Nat.beq B G||Nat.beq B a4||Nat.beq B C)&&(Nat.beq a4 D||Nat.beq a4 B||Nat.beq a4 F||Nat.beq a4 A)
def Hw(m:ℕ):Bool :=
 let D:=EF m;let E:=EK m;let G:=EH m;let a4:=EY m;let B:=EI m;let F:=EL m;let A:=EM m;let C:=EN m
 (Nat.beq C B||Nat.beq C A)&&(Nat.beq A F||Nat.beq A C||Nat.beq A a4) &&
 (Nat.beq B E||Nat.beq B a4||Nat.beq B C)&&(Nat.beq a4 D||Nat.beq a4 G||Nat.beq a4 B||Nat.beq a4 A)
def NT(E F:ℕ):Bool :=
 let e:=Nat.beq;let I:=EF E;let D:=EK E;let J:=EY E;let B:=EI E;let L:=EN E;let C:=EJ F;let K:=EF F;let A:=EH F;let G:=EY F;let H:=EL F
 (e D I||e D B||e D C)&&(e B D||e B J||e B L||e B A) &&
 (e C K||e C A||e C D)&&(e A C||e A G||e A H||e A B)
def Ge(C B G D:ℕ):Bool :=
 let e:=Nat.beq;let g:=EF C;let S:=EK C;let j:=EH C;let X:=EY C;let L:=EI C;let V:=EL C;let N:=EM C;let H:=EN C;let W:=EJ B;let i:=EF B;let I:=EH B;let Y:=EY B;let b:=EI B;let F:=EL B;let J:=EM B;let r8:=EN B;let Q:=EJ G;let O:=EF G;let A:=EK G;let d:=EH G;let Z:=EY G;let K:=EI G;let f:=EM G;let T:=EN G;let E:=EJ D;let P:=EF D;let U:=EK D;let M:=EH D;let a:=EY D;let c:=EI D;let R:=EL D;let h:=EM D
 (e S g||e S L||e S W)&&(e L S||e L X||e L H||e L I)&&(e V j||e V N||e V Q) &&
 (e N V||e N X||e N H||e N O)&&(e H L||e H N||e H F||e H A)&&(e W i||e W I||e W S) &&
 (e I W||e I Y||e I F||e I L)&&(e F I||e F J||e F H||e F E)&&(e J F||e J Y||e J r8||e J P) &&
 (e r8 b||e r8 J||e r8 U)&&(e Q d||e Q O||e Q V)&&(e O Q||e O Z||e O A||e O N) &&
 (e A O||e A K||e A H||e A E)&&(e K A||e K Z||e K T||e K M)&&(e T K||e T f||e T R) &&
 (e E P||e E M||e E F||e E A)&&(e P E||e P U||e P a||e P J)&&(e U P||e U c||e U r8) &&
 (e M E||e M a||e M R||e M K)&&(e R M||e R h||e R T)
def JQ(a b c:ℕ):Bool:=Nat.ble a (Nat.add b c)&&Nat.ble (Nat.add b c) (Nat.add a 1)
def Le(B C A:ℕ):Bool :=
 JQ (EJ B) (EJ C) (EJ A)&&JQ (EF B) (EF C) (EF A)&&JQ (EK B) (EK C) (EK A) &&
 JQ (EH B) (EH C) (EH A)&&JQ (EY B) (EY C) (EY A)&&JQ (EI B) (EI C) (EI A) &&
 JQ (EL B) (EL C) (EL A)&&JQ (EM B) (EM C) (EM A)&&JQ (EN B) (EN C) (EN A)
def HA(p:ℕ->Bool) (A:ℕ->ℕ) (k:ℕ):ℕ->List ℕ->List ℕ
 | 0,acc=>acc
 | n+1,acc=>if Nat.beq (C6 n) 4&&p n&&Nat.beq (A n) k then HA p A k n (n :: acc) else HA p A k n acc
def R3:ℕ->List ℕ->List ℕ
 | 0,acc=>acc
 | n+1,acc=>if Nat.beq (C6 n) 4&&Id n then R3 n (n :: acc) else R3 n acc
def Mp:=R3 512 []
def Tx:=HA Fo FF 7 512 []
def TB:=HA Fo FF 10 512 []
def TC:=HA Fo FF 13 512 []
def TD:=HA Fo FF 19 512 []
def TE:=HA Fo FF 22 512 []
def TF:=HA Fo FF 25 512 []
def TG:=HA Fo FF 28 512 []
def TH:=HA Fo FF 34 512 []
def TI:=HA Fo FF 37 512 []
def TJ:=HA Fo FF 40 512 []
def TK:=HA Fo FF 49 512 []
def TL:=HA Fo FF 52 512 []
def K0:ℕ->List ℕ
 | 7=>Tx | 10=>TB | 13=>TC | 19=>TD | 22=>TE | 25=>TF
 | 28=>TG | 34=>TH | 37=>TI | 40=>TJ | 49=>TK | 52=>TL | _=>[]
def Ty:=HA Fp FG 7 512 []
def TN:=HA Fp FG 10 512 []
def TO:=HA Fp FG 13 512 []
def TP:=HA Fp FG 19 512 []
def TQ:=HA Fp FG 22 512 []
def TR:=HA Fp FG 25 512 []
def TS:=HA Fp FG 28 512 []
def TT:=HA Fp FG 34 512 []
def TU:=HA Fp FG 37 512 []
def TV:=HA Fp FG 40 512 []
def TW:=HA Fp FG 49 512 []
def TX:=HA Fp FG 52 512 []
def K3:ℕ->List ℕ
 | 7=>Ty | 10=>TN | 13=>TO | 19=>TP | 22=>TQ | 25=>TR
 | 28=>TS | 34=>TT | 37=>TU | 40=>TV | 49=>TW | 52=>TX | _=>[]
def NU(A B:ℕ):List ℕ->ℕ->ℕ
 | [],acc=>acc
 | bl :: rest,acc=>if Le A B bl then let C:=Nat.sub (Nat.add B bl) A;if Hw C&&Ge A B bl C then NU A B rest (Nat.add acc 1) else NU A B rest acc else NU A B rest acc
def OO(B:ℕ) (A:List ℕ):List ℕ->ℕ->ℕ
 | [],acc=>acc
 | tr :: rest,acc=>if NT B tr then OO B A rest (NU B tr A acc) else OO B A rest acc
def Pi:List ℕ->ℕ->ℕ
 | [],acc=>acc
 | tl :: rest,acc=>Pi rest (OO tl (K3 (FG tl)) (K0 (FF tl)) acc)
lemma Tz:Pi Mp 0=540:=by decide +kernel
lemma Sn:∀(n a b c:ℕ),a<2^n->b<2^n->c<2^n -> (∀k<n,(a/2^k)%2<=(b/2^k)%2+(c/2^k)%2/\(b/2^k)%2+(c/2^k)%2<=(a/2^k)%2+1) -> a<=b+c/\b+c-a<2^n/\∀k<n,((b+c-a)/2^k)%2+(a/2^k)%2=(b/2^k)%2+(c/2^k)%2
 | 0,_,_,_,ha,hb,hc,_=>by simp only[pow_zero]at ha hb hc;exact⟨by omega,by omega,λ _ _=>by omega⟩
 | n+1,a,b,c,ha,hb,hc,hbits=>by
  have C:=hbits 0 (by omega);simp only[pow_zero,XD]at C
  have E:2^(n+1)=2*2^n:=by ring
  rcases Sn n (a/2) (b/2) (c/2) (by omega) (by omega) (by omega) (λ k F=>by simpa[pow_succ,WZ (2^k) 2,<-XE] using hbits (k+1) (by omega)) with⟨G,H,B⟩
  have A:b+c-a=(b%2+c%2-a%2)+2*(b/2+c/2-a/2):=by omega
  refine⟨by omega,by omega,λ k F=>?_⟩
  cases k with
  | zero=>simp only[pow_zero,XD,A];omega
  | succ k=>have D:(b+c-a)/2=b/2+c/2-a/2:=(by rw[A];omega);simpa[pow_succ,WZ (2^k) 2,<-XE,D] using B k (by omega)
def BW(x k:ℕ):Bool:=(x>>>k)%2==1
def JH(f:Fin 3->Bool):Fin 8:=⟨(f 0).toNat+2*((f 1).toNat+2*(f 2).toNat),by cases f 0<;>cases f 1<;>cases f 2<;>decide⟩
lemma Kf(f:Fin 3->Bool) (r:Fin 3):BW (JH f).1 r.1=f r:=by fin_cases r<;>(dsimp[JH];generalize f 0=a;generalize f 1=b;generalize f 2=c;revert a b c;decide)
lemma Kg(x:Fin 8):JH (λ r:Fin 3=>BW x.1 r.1)=x:=by revert x;decide
def B2(M:Fin 3->Fin 3->Bool):Fin 512 :=
 ⟨∑r:Fin 3,∑c:Fin 3,(M r c).toNat*2^(3*r.1+c.1),by
  have h:∀r c:Fin 3,(M r c).toNat*2^(3*r.1+c.1)<=2^(3*r.1+c.1):=λ r c=>by cases M r c<;>simp
  exact Nat.lt_succ_of_le ((sum_le_sum λ r _=>sum_le_sum λ c _=>h r c).trans (by decide:(∑r:Fin 3,∑c:Fin 3,2^(3*r.1+c.1))<=511))⟩
def C1(m:ℕ) (r c:Fin 3):Bool:=(m/2^(3*r.1+c.1))%2==1
lemma Eu(M:Fin 3->Fin 3->Bool) (r c:Fin 3):C1 (B2 M).1 r c=M r c:=by
 have h:∀(x:ℕ) (b:Bool),x%2=b.toNat->(x%2==1)=b:=λ _ b A=>by cases b<;>simp[A]
 have A:∀x:Bool,x.toNat<2:=λ x=>by cases x<;>simp
 have:=A (M 0 0);have:=A (M 0 1);have:=A (M 0 2);have:=A (M 1 0);have:=A (M 1 1);have:=A (M 1 2);have:=A (M 2 0);have:=A (M 2 1);have:=A (M 2 2)
 fin_cases r<;>fin_cases c<;>(dsimp only[C1];apply h;simp only[B2,Uk,Uh,Ui,Uj,Wz,W0,Fin.reduceFinMk];norm_num;omega)
lemma FT(m:Fin 512):B2 (C1 m.1)=m:=by revert m;decide +kernel
lemma Dh(m:ℕ): EJ m=(C1 m 0 0).toNat/\EF m=(C1 m 0 1).toNat/\EK m=(C1 m 0 2).toNat /\ EH m=(C1 m 1 0).toNat/\EY m=(C1 m 1 1).toNat/\EI m=(C1 m 1 2).toNat /\ EL m=(C1 m 2 0).toNat/\EM m=(C1 m 2 1).toNat/\EN m=(C1 m 2 2).toNat:=by
 have h:∀x:ℕ,x%2=((x%2==1):Bool).toNat:=λ x=>by rcases (by omega:x%2=0\/x%2=1) with e | e<;>simp[e]
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>(simp only[EJ,EF,EK,EH,EY,EI,EL,EM,EN,C1,Uh,Ui,Uj];norm_num;exact h _)
def Qx:List ℕ:=[7,10,13,19,22,25,28,34,37,40,49,52]
lemma So:Mp.Nodup/\(∀x∈Mp,x<512)/\(∀x:Fin 512,x.1∈Mp↔C6 x.1=4/\Id x.1=true):=by decide +kernel
lemma T0:(∀y:Fin 512,C6 y.1=4->Fo y.1=true->FF y.1∈Qx)/\(∀k∈Qx,(K0 k).Nodup/\(∀y∈K0 k,y<512)/\(∀y:Fin 512,y.1∈K0 k↔C6 y.1=4/\Fo y.1=true/\FF y.1=k)):=by decide +kernel
lemma T1:(∀y:Fin 512,C6 y.1=4->Fp y.1=true->FG y.1∈Qx)/\(∀k∈Qx,(K3 k).Nodup/\(∀y∈K3 k,y<512)/\(∀y:Fin 512,y.1∈K3 k↔C6 y.1=4/\Fp y.1=true/\FG y.1=k)):=by decide +kernel
lemma T2(x:Fin 512) (B:C6 x.1=4) (A:Id x.1=true):FF x.1∈Qx/\FG x.1∈Qx:=by revert x B A;decide +kernel
lemma T3(B C:ℕ) (L:List ℕ) (D:ℕ): NU B C L D=D+(L.filter λ A=>Le B C A&&Hw (C+A-B)&&Ge B C A (C+A-B)).length:=by
 induction L generalizing D with
 | nil=>simp[NU]
 | cons A rest ih =>
  simp only[NU,W1,Vo,Vn];cases Le B C A<;>cases Hw (C+A-B)<;>cases Ge B C A (C+A-B)<;>simp[ih,W2,Vu]
lemma T4(A:ℕ) (F D:List ℕ) (C:ℕ): OO A F D C=C+(D.map λ B=>if NT A B then (F.filter λ E=>Le A B E&&Hw (B+E-A)&&Ge A B E (B+E-A)).length else 0).sum:=by
 induction D generalizing C with
 | nil=>simp[OO]
 | cons B rest ih=>simp only[OO,Uq,Uw];split_ifs;rw[ih,T3];omega;rw[ih];omega
lemma T5(B:List ℕ) (C:ℕ): Pi B C=C+(B.map λ A=>((K0 (FF A)).map λ D=>if NT A D then ((K3 (FG A)).filter λ E=>Le A D E&&Hw (D+E-A)&&Ge A D E (D+E-A)).length else 0).sum).sum:=by
 induction B generalizing C with
 | nil=>simp[Pi]
 | cons A rest ih=>simp only[Pi,Uq,Uw];rw[ih,T4];omega
lemma T6(A B C D:ℕ) (h:Ge A B C D=true):NT A B=true:=by simp only[Ge,NT,Vb]at h ⊢;exact⟨⟨⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩,h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩,h.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
lemma Q9(M:Fin 3->Fin 3->Bool):C6 (B2 M).1=By M:=by have h:=Dh (B2 M).1;simp only[Eu]at h;simp only[C6,By,Uk,h];omega
lemma IG(x y z:Bool):x.toNat+y.toNat+z.toNat<=3:=by cases x<;>cases y<;>cases z<;>decide
lemma SF(B A:Fin 3->Fin 3->Bool): FF (B2 B).1=FF (B2 A).1↔∀c:Fin 3,∑r:Fin 3,(B r c).toNat=∑r:Fin 3,(A r c).toNat:=by
 have D:=Dh (B2 B).1;have C:=Dh (B2 A).1;simp only[Eu]at D C;simp only[FF,D,C];constructor
 · intro E c;have:=IG (B 0 0) (B 1 0) (B 2 0);have:=IG (B 0 1) (B 1 1) (B 2 1);have:=IG (B 0 2) (B 1 2) (B 2 2);have:=IG (A 0 0) (A 1 0) (A 2 0);have:=IG (A 0 1) (A 1 1) (A 2 1);have:=IG (A 0 2) (A 1 2) (A 2 2);fin_cases c<;>simp only[Uk,Wz,W0,Fin.reduceFinMk]<;>omega
 · intro h;have:=h 0;have:=h 1;have:=h 2;simp only[Uk]at *;omega
lemma SG(B A:Fin 3->Fin 3->Bool): FG (B2 B).1=FG (B2 A).1↔∀r:Fin 3,∑c:Fin 3,(B r c).toNat=∑c:Fin 3,(A r c).toNat:=by
 have D:=Dh (B2 B).1;have C:=Dh (B2 A).1;simp only[Eu]at D C;simp only[FG,D,C];constructor
 · intro E r;have:=IG (B 0 0) (B 0 1) (B 0 2);have:=IG (B 1 0) (B 1 1) (B 1 2);have:=IG (B 2 0) (B 2 1) (B 2 2);have:=IG (A 0 0) (A 0 1) (A 0 2);have:=IG (A 1 0) (A 1 1) (A 1 2);have:=IG (A 2 0) (A 2 1) (A 2 2);fin_cases r<;>simp only[Uk,Wz,W0,Fin.reduceFinMk]<;>omega
 · intro h;have:=h 0;have:=h 1;have:=h 2;simp only[Uk]at *;omega
lemma R4(B C A:Fin 512): Le B.1 C.1 A.1=true↔∀k<9,(B.1/2^k)%2<=(C.1/2^k)%2+(A.1/2^k)%2/\(C.1/2^k)%2+(A.1/2^k)%2<=(B.1/2^k)%2+1:=by
 simp only[Le,JQ,Vb,Wp,EJ,EF,EK,EH,EY,EI,EL,EM,EN,Vo];constructor
 · intro h k D;interval_cases k<;>simp_all
 · intro h;refine⟨⟨⟨⟨⟨⟨⟨⟨by simpa using h 0 (by omega),by simpa using h 1 (by omega)⟩,by simpa using h 2 (by omega)⟩,by simpa using h 3 (by omega)⟩,by simpa using h 4 (by omega)⟩,by simpa using h 5 (by omega)⟩,by simpa using h 6 (by omega)⟩,by simpa using h 7 (by omega)⟩,by simpa using h 8 (by omega)⟩
def E9(B C A D:ℕ) (i j:Fin (6+0)):Bool :=
 if hi:i.1<3 then if hj:j.1<3 then C1 B ⟨i.1,hi⟩ ⟨j.1,hj⟩ else C1 C ⟨i.1,hi⟩ ⟨j.1-3,by omega⟩
 else if hj:j.1<3 then C1 A ⟨i.1-3,by omega⟩ ⟨j.1,hj⟩ else C1 D ⟨i.1-3,by omega⟩ ⟨j.1-3,by omega⟩
lemma ER{a b:Prop} (x:a) (h:a->b:=by intro h;(first | (rcases h with h | h | h | h) | (rcases h with h | h | h) | (rcases h with h | h))<;>simp only[h,true_or,or_true]):b:=h x
lemma Sp(B A C D:ℕ): Mo 0 0 (E9 B A C D)↔Id B=true/\Fo A=true/\Fp C=true/\Hw D=true/\Ge B A C D=true:=by
 have AD:=Dh B;have AE:=Dh A;have AC:=Dh C;have AB:=Dh D;have E:∀a b:Bool,(Nat.beq a.toNat b.toNat=true)↔(a=b):=λ a b=>by cases a<;>cases b<;>decide
 have x:∀i j:Fin (6+0),(∃q,Ce (i,j) q/\E9 B A C D q.1 q.2=E9 B A C D i j) ↔
     (∃_:i.1>0,E9 B A C D i j=E9 B A C D ⟨i.1-1,by omega⟩ j) \/
     (∃hi:i.1+1<6,E9 B A C D i j=E9 B A C D ⟨i.1+1,hi⟩ j) \/
     (∃_:j.1>0,E9 B A C D i j=E9 B A C D i ⟨j.1-1,by omega⟩) \/
     (∃hj:j.1+1<6,E9 B A C D i j=E9 B A C D i ⟨j.1+1,hj⟩):=by
   intro i j;have:=i.isLt;have:=j.isLt;constructor
   · rintro⟨⟨qi,qj⟩,⟨hi,hj | hj⟩ | ⟨hj,hi | hi⟩,he⟩<;>(dsimp at hi hj;first | subst hi | subst hj)
     · right;right;right;exact⟨by omega,by rw[<-he];congr 1;exact Uf (by dsimp;try omega)⟩
     · right;right;left;exact⟨by omega,by rw[<-he];congr 1;exact Uf (by dsimp;try omega)⟩
     · right;left;exact⟨by omega,by rw[<-he];congr 1;exact Uf (by dsimp;try omega)⟩
     · left;exact⟨by omega,by rw[<-he];congr 1;exact Uf (by dsimp;try omega)⟩
   · rintro (⟨h,he⟩ | ⟨h,he⟩ | ⟨h,he⟩ | ⟨h,he⟩)
     · exact⟨(⟨i.1-1,by omega⟩,j),Or.inr ⟨rfl,Or.inr (by dsimp;omega)⟩,he.symm⟩
     · exact⟨(⟨i.1+1,h⟩,j),Or.inr ⟨rfl,Or.inl rfl⟩,he.symm⟩
     · exact⟨(i,⟨j.1-1,by omega⟩),Or.inl ⟨rfl,Or.inr (by dsimp;omega)⟩,he.symm⟩
     · exact⟨(i,⟨j.1+1,h⟩),Or.inl ⟨rfl,Or.inl rfl⟩,he.symm⟩
 have y:∀P:Fin (6+0)->Prop,(∀i:Fin (6+0),P i)↔P 0/\P 1/\P 2/\P 3/\P 4/\P 5:=λ P=>⟨λ h=>⟨h 0,h 1,h 2,h 3,h 4,h 5⟩,fun⟨h0,h1,h2,h3,h4,h5⟩ i=>by fin_cases i<;>assumption⟩
 have t:(0:Fin (6+0)).1=0/\(1:Fin (6+0)).1=1/\(2:Fin (6+0)).1=2/\(3:Fin (6+0)).1=3/\(4:Fin (6+0)).1=4/\(5:Fin (6+0)).1=5:=by decide
 have z:∀P:False->Prop,(∃h:False,P h)↔False:=λ _=>⟨fun⟨h,_⟩=>h,False.elim⟩;have AA:∀P:True->Prop,(∃h:True,P h)↔P trivial:=λ _=>⟨fun⟨_,h⟩=>h,λ h=>⟨trivial,h⟩⟩
 simp only[Mo,Prod.forall,y,x,t,
   show (0:ℕ)>0↔False by decide,show (1:ℕ)>0↔True by decide,show (2:ℕ)>0↔True by decide,show (3:ℕ)>0↔True by decide,show (4:ℕ)>0↔True by decide,show (5:ℕ)>0↔True by decide,
   show (0:ℕ)+1<6↔True by decide,show (1:ℕ)+1<6↔True by decide,show (2:ℕ)+1<6↔True by decide,show (3:ℕ)+1<6↔True by decide,show (4:ℕ)+1<6↔True by decide,show (5:ℕ)+1<6↔False by decide,
   show (1:ℕ)-1=0 by rfl,show (2:ℕ)-1=1 by rfl,show (3:ℕ)-1=2 by rfl,show (4:ℕ)-1=3 by rfl,show (5:ℕ)-1=4 by rfl,
   show (0:ℕ)+1=1 by rfl,show (1:ℕ)+1=2 by rfl,show (2:ℕ)+1=3 by rfl,show (3:ℕ)+1=4 by rfl,show (4:ℕ)+1=5 by rfl,z,AA,false_or,VO]
 simp only[E9,t,Id,Fo,Fp,Hw,Ge,AD,AE,AC,AB,Vb,Vj,E,
   show (0:ℕ)<3↔True by decide,show (1:ℕ)<3↔True by decide,show (2:ℕ)<3↔True by decide,
   show (3:ℕ)<3↔False by decide,show (4:ℕ)<3↔False by decide,show (5:ℕ)<3↔False by decide,
   show (3:ℕ)-3=0 by rfl,show (4:ℕ)-3=1 by rfl,show (5:ℕ)-3=2 by rfl,↓reduceDIte,Wz,W0,Fin.reduceFinMk]
 simp only[VN,or_assoc];constructor
 · rintro⟨Q,g,H,n,W,O,R,G,U,m,M,o,J,I,w,d,e,N,p,S,Z,k,v,c,F,V,L,l,r,f,T,X,Y,s,K,u⟩
   exact⟨ER Q,ER g,ER R,ER G,ER O,ER W,ER o,ER M,ER T,ER X,ER F,ER V,ER u,ER K,ER f,ER r,ER H,ER U,ER J,ER I,ER w,ER n,ER m,ER d,ER e,ER N,ER p,ER S,ER Z,ER L,ER Y,ER k,ER v,ER c,ER l,ER s⟩
 · rintro⟨Q,g,R,G,O,W,o,M,T,X,F,V,u,K,f,r,H,U,J,I,w,n,m,d,e,N,p,S,Z,L,Y,k,v,c,l,s⟩
   exact⟨ER Q,ER g,ER H,ER n,ER W,ER O,ER R,ER G,ER U,ER m,ER M,ER o,ER J,ER I,ER w,ER d,ER e,ER N,ER p,ER S,ER Z,ER k,ER v,ER c,ER F,ER V,ER L,ER l,ER r,ER f,ER T,ER X,ER Y,ER s,ER K,ER u⟩
def Pj(q:Fin 512×Fin 512×Fin 512):Prop :=
 C6 q.1.1=4/\Id q.1.1=true/\C6 q.2.1.1=4/\Fo q.2.1.1=true/\FF q.2.1.1=FF q.1.1 /\
 C6 q.2.2.1=4/\Fp q.2.2.1=true/\FG q.2.2.1=FG q.1.1/\Le q.1.1 q.2.1.1 q.2.2.1=true /\
 Hw (q.2.1.1+q.2.2.1-q.1.1)=true/\Ge q.1.1 q.2.1.1 q.2.2.1 (q.2.1.1+q.2.2.1-q.1.1)=true
open Classical in lemma UJ :
   (Mp.map λ A=>((K0 (FF A)).map λ B=>if NT A B then ((K3 (FG A)).filter λ C=>Le A B C&&Hw (B+C-A)&&Ge A B C (B+C-A)).length else 0).sum).sum =
   (univ.filter Pj).card:=by
 have M:∀(L:List ℕ) (f:ℕ->ℕ) (S:Finset (Fin 512)),L.Nodup->(∀x∈L,x<512)->(∀x:Fin 512,x.1∈L↔x∈S)->(L.map f).sum=∑x∈S,f x.1:=λ L f S J K hm=>by
   rw[<-XS f J];exact WE (λ x N=>⟨x,K x (List.mem_toFinset.mp N)⟩) (λ x N=>(hm _).mp (List.mem_toFinset.mp N)) (λ _ _ _ _ h=>congrArg Fin.val h) (λ y Q=>⟨y.1,List.mem_toFinset.mpr ((hm y).mpr Q),rfl⟩) λ _ _=>rfl
 have R:∀(L:List ℕ) (p:ℕ->Bool) (S:Finset (Fin 512)),L.Nodup->(∀x∈L,x<512)->(∀x:Fin 512,x.1∈L↔x∈S)->(L.filter p).length=(S.filter λ x=>p x.1=true).card:=λ L p S J K hm=>by
   have P:∀L:List ℕ,(L.filter p).length=(L.map λ x=>if p x then 1 else 0).sum:=λ L=>by induction L with | nil=>rfl | cons x xs ih=>simp only[W1,Uq,Uw];cases p x<;>simp[ih,Vu]
   rw[P L,M L _ S J K hm,WH]
 rw[M Mp _ (univ.filter λ x:Fin 512=>C6 x.1=4/\Id x.1=true) So.1 So.2.1 (λ x=>by simpa using So.2.2 x),WF,WH,Vz]
 refine V3 rfl λ A _=>?_;rw[Vz];by_cases D:C6 A.1=4/\Id A.1=true
 · simp only[D,↓reduceIte];have O:=T2 A D.1 D.2;have F:=T0.2 _ O.1;have G:=T1.2 _ O.2;rw[M _ _ (univ.filter λ y:Fin 512=>C6 y.1=4/\Fo y.1=true/\FF y.1=FF A.1) F.1 F.2.1 (λ y=>by simpa using F.2.2 y),WF]
   refine V3 rfl λ B _=>?_;by_cases H:C6 B.1=4/\Fo B.1=true/\FF B.1=FF A.1
   · simp only[H,↓reduceIte];by_cases E:NT A.1 B.1=true
     · simp only[E,↓reduceIte];rw[R _ _ (univ.filter λ y:Fin 512=>C6 y.1=4/\Fp y.1=true/\FG y.1=FG A.1) G.1 G.2.1 (λ y=>by simpa using G.2.2 y),WH,WF]
       refine V3 rfl λ C _=>?_;simp only[Pj,D,H,VD,Vb];by_cases I:C6 C.1=4/\Fp C.1=true/\FG C.1=FG A.1
       · rcases I with⟨V,U,T⟩;simp only[V,U,T,VD,↓reduceIte];cases Le A.1 B.1 C.1<;>cases Hw (B.1+C.1-A.1)<;>cases Ge A.1 B.1 C.1 (B.1+C.1-A.1)<;>simp
       · simp only[I,↓reduceIte];rw[VJ];exact λ h=>I ⟨h.1,h.2.1,h.2.2.1⟩
     · simp only[E,Va,↓reduceIte];symm;exact WK λ C _=>by split_ifs with hp;exact absurd (T6 _ _ _ _ hp.2.2.2.2.2.2.2.2.2.2) E;rfl
   · simp only[H,↓reduceIte];symm;exact WK λ C _=>by split_ifs with hp;exact absurd ⟨hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1⟩ H;rfl
 · simp only[D,↓reduceIte];symm;exact WK λ _ _=>WK λ _ _=>by split_ifs with hp;exact absurd ⟨hp.1,hp.2.1⟩ D;rfl
lemma Sq(g:Fin (6+0)->Fin (6+0)->Bool) (B:∀r c:Fin 3,(DM g r c).toNat+(Dg g r c).toNat=(DX g r c).toNat+(DV g r c).toNat): Le (B2 (DM g)).1 (B2 (DX g)).1 (B2 (DV g)).1=true /\ (B2 (DX g)).1+(B2 (DV g)).1-(B2 (DM g)).1=(B2 (Dg g)).1:=by
 have A:∀(M:Fin 3->Fin 3->Bool) (r c:Fin 3),((B2 M).1/2^(3*r.1+c.1))%2=(M r c).toNat:=λ M r c=>by
  have:=Eu M r c;simp only[C1]at this;cases J:M r c<;>simp[J]at this ⊢<;>omega
 have C:Le (B2 (DM g)).1 (B2 (DX g)).1 (B2 (DV g)).1=true:=by
  rw[R4];intro k K;let r:Fin 3:=⟨k/3,by omega⟩;let c:Fin 3:=⟨k%3,by omega⟩
  rw[show k=3*r.1+c.1 by dsimp[r,c];omega,A,A,A];have:=B r c;have:(Dg g r c).toNat<=1:=by cases Dg g r c<;>simp
  omega
 have D:=Sn 9 _ _ _ (B2 (DM g)).isLt (B2 (DX g)).isLt (B2 (DV g)).isLt ((R4 _ _ _).mp C)
 have F:C1 ((B2 (DX g)).1+(B2 (DV g)).1-(B2 (DM g)).1)=Dg g:=by
  funext r c;have H:=D.2.2 (3*r.1+c.1) (by omega);rw[A,A,A]at H;have I:=B r c
  simp only[C1];cases G:Dg g r c<;>simp[G]at I ⊢<;>omega
 have E:=FT ⟨_,D.2.1⟩;rw[F]at E;exact⟨C,(congrArg Fin.val E).symm⟩
lemma UK(B C A D:ℕ): DM (E9 B C A D)=C1 B/\DX (E9 B C A D)=C1 C /\ DV (E9 B C A D)=C1 A/\Dg (E9 B C A D)=C1 D:=by refine⟨?_,?_,?_,?_⟩<;>(funext r c;dsimp only[DM,DX,DV,Dg,E9];have:=r.isLt;have:=c.isLt;split_ifs;all_goals first | omega | exact congrArg₂ (C1 _) (Uf (by dsimp;try omega)) (Uf (by dsimp;try omega)))
lemma Sr(g:Fin (6+0)->Fin (6+0)->Bool): E9 (B2 (DM g)).1 (B2 (DX g)).1 (B2 (DV g)).1 (B2 (Dg g)).1=g:=by
 funext i j;dsimp only[E9];have:=i.isLt;have:=j.isLt
 split_ifs<;>(rw[Eu];exact congrArg₂ g (Uf (by dsimp only[DM,DX,DV,Dg];try omega)) (Uf (by dsimp only[DM,DX,DV,Dg];try omega)))
lemma UL(g:Fin (6+0)->Fin (6+0)->Bool) (N:DR 0 0 g): Pj (B2 (DM g),B2 (DX g),B2 (DV g)):=by
 rcases N with⟨M,A⟩;rcases (E1 g).mp M with⟨E,B,C,D⟩;simp only[By,XF,WL,VU]at B C D;have G:C6 (B2 (DM g)).1=4:=by rw[Q9];exact B
 have L:=(SF _ _).mpr λ c=>(D c).symm;have K:=(SG _ _).mpr λ r=>(C r).symm;have I:C6 (B2 (DX g)).1=4:=by rw[Q9,By,WC,V3 rfl λ c _=>(D c).symm,WC];exact B
 have H:C6 (B2 (DV g)).1=4:=by rw[Q9,By,V3 rfl λ r _=>(C r).symm];exact B
 rcases Sq g E with⟨F,J⟩;rw[<-Sr g,Sp]at A;dsimp only[Pj];rw[J];exact⟨G,A.1,I,A.2.1,L,H,A.2.2.1,K,F,A.2.2.2.1,A.2.2.2.2⟩
lemma UM(q:Fin 512×Fin 512×Fin 512) (P:Pj q): ∃g:Fin (6+0)->Fin (6+0)->Bool,DR 0 0 g/\(B2 (DM g),B2 (DX g),B2 (DV g))=q:=by
 rcases q with⟨A,C,D⟩;rcases P with⟨J,K,U,L,R,T,O,Q,H,M,G⟩;have I:=Sn 9 A.1 C.1 D.1 A.isLt C.isLt D.isLt ((R4 A C D).mp H);let N:Fin 512:=⟨C.1+D.1-A.1,I.2.1⟩;let g:=E9 A.1 C.1 D.1 N.1;rcases UK A.1 C.1 D.1 N.1 with⟨B,E,F,S⟩;refine⟨g,⟨(E1 g).mpr ⟨?_,?_,?_,?_⟩,(Sp _ _ _ _).mpr ⟨K,L,O,M,G⟩⟩,by simp only[g,B,E,F,FT]⟩
 · intro r c;dsimp only[g];rw[B,E,F,S];have W:=I.2.2 (3*r.1+c.1) (by omega)
   have V:∀x:ℕ,((x%2==1):Bool).toNat=x%2:=λ x=>by rcases (by omega:x%2=0\/x%2=1) with e | e<;>simp[e]
   simp only[C1,N,V];omega
 · dsimp only[g];simp only[By,XF,WL,VU,B]
   have:=Q9 (C1 A.1);rw[FT]at this;simpa only[By] using this.symm.trans J
 · intro r;dsimp only[g];simp only[XF,VU,B,F];exact ((SG (C1 D.1) (C1 A.1)).mp (by simp only[FT];exact Q) r).symm
 · intro c;dsimp only[g];simp only[XF,VU,B,E];exact ((SF (C1 C.1) (C1 A.1)).mp (by simp only[FT];exact R) c).symm
open Classical in lemma TY:a 6=540:=by
 rw[show (6:ℕ)=6+0 by rfl,J9 0,<-Tz,T5,Vv,UJ,<-XT]
 refine Fintype.card_congr (Equiv.ofBijective (λ g:{g:Fin (6+0)->Fin (6+0)->Bool // DR 0 0 g}=>⟨(B2 (DM g.1),B2 (DX g.1),B2 (DV g.1)),UL g.1 g.2⟩) ⟨?_,λ q=>by obtain⟨g,hg,e⟩:=UM q.1 q.2;exact⟨⟨g,hg⟩,Subtype.ext e⟩⟩)
 intro C B G;have A:=congrArg Subtype.val G;simp only[Um]at A;have D:=(Sq C.1 ((E1 C.1).mp C.2.1).1).2;have E:=(Sq B.1 ((E1 B.1).mp B.2.1).1).2;have F:B2 (Dg C.1)=B2 (Dg B.1):=Uf (by rw[<-D,<-E,A.1,A.2.1,A.2.2])
 exact Subtype.ext (by rw[<-Sr C.1,<-Sr B.1,A.1,A.2.1,A.2.2,F])
end
section
open Finset
structure Tet where
 (v000 v001 v002 v003 v004 v010 v011 v012 v013 v020 v021 v022 v030 v031 v040 v100 v101 v102 v103 v110 v111 v112 v120 v121 v130 v200 v201 v202 v210 v211 v220 v300 v301 v310 v400:ℕ)
def Tet.zero:Tet:=⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
def Tet.add (x y:Tet):Tet :=
 ⟨x.v000+y.v000,x.v001+y.v001,x.v002+y.v002,x.v003+y.v003,x.v004+y.v004,x.v010+y.v010,x.v011+y.v011,x.v012+y.v012,x.v013+y.v013,x.v020+y.v020,x.v021+y.v021,x.v022+y.v022,x.v030+y.v030,x.v031+y.v031,x.v040+y.v040,x.v100+y.v100,x.v101+y.v101,x.v102+y.v102,x.v103+y.v103,x.v110+y.v110,x.v111+y.v111,x.v112+y.v112,x.v120+y.v120,x.v121+y.v121,x.v130+y.v130,x.v200+y.v200,x.v201+y.v201,x.v202+y.v202,x.v210+y.v210,x.v211+y.v211,x.v220+y.v220,x.v300+y.v300,x.v301+y.v301,x.v310+y.v310,x.v400+y.v400⟩
def Tet.get (t:Tet) (a b c:ℕ):ℕ :=
 match a with
 | 0=>match b with
  | 0=>match c with | 0=>t.v000 | 1=>t.v001 | 2=>t.v002 | 3=>t.v003 | 4=>t.v004 | _=>0
  | 1=>match c with | 0=>t.v010 | 1=>t.v011 | 2=>t.v012 | 3=>t.v013 | _=>0
  | 2=>match c with | 0=>t.v020 | 1=>t.v021 | 2=>t.v022 | _=>0
  | 3=>match c with | 0=>t.v030 | 1=>t.v031 | _=>0
  | 4=>match c with | 0=>t.v040 | _=>0
  | _=>0
 | 1=>match b with
  | 0=>match c with | 0=>t.v100 | 1=>t.v101 | 2=>t.v102 | 3=>t.v103 | _=>0
  | 1=>match c with | 0=>t.v110 | 1=>t.v111 | 2=>t.v112 | _=>0
  | 2=>match c with | 0=>t.v120 | 1=>t.v121 | _=>0
  | 3=>match c with | 0=>t.v130 | _=>0
  | _=>0
 | 2=>match b with
  | 0=>match c with | 0=>t.v200 | 1=>t.v201 | 2=>t.v202 | _=>0
  | 1=>match c with | 0=>t.v210 | 1=>t.v211 | _=>0
  | 2=>match c with | 0=>t.v220 | _=>0
  | _=>0
 | 3=>match b with
  | 0=>match c with | 0=>t.v300 | 1=>t.v301 | _=>0
  | 1=>match c with | 0=>t.v310 | _=>0
  | _=>0
 | 4=>match b with
  | 0=>match c with | 0=>t.v400 | _=>0
  | _=>0
 | _=>0
def Tet.unit (a b c:ℕ):Tet :=
 let f x y z:=if a==x&&b==y&&c==z then 1 else 0
 ⟨f 0 0 0,f 0 0 1,f 0 0 2,f 0 0 3,f 0 0 4,f 0 1 0,f 0 1 1,f 0 1 2,f 0 1 3,f 0 2 0,f 0 2 1,f 0 2 2,f 0 3 0,f 0 3 1,f 0 4 0,f 1 0 0,f 1 0 1,f 1 0 2,f 1 0 3,f 1 1 0,f 1 1 1,f 1 1 2,f 1 2 0,f 1 2 1,f 1 3 0,f 2 0 0,f 2 0 1,f 2 0 2,f 2 1 0,f 2 1 1,f 2 2 0,f 3 0 0,f 3 0 1,f 3 1 0,f 4 0 0⟩
def Tet.shift (A:ℕ) (t:Tet):Tet :=
 match A with
 | 0=>t
 | 1=>⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,t.v000,t.v001,t.v002,t.v003,t.v010,t.v011,t.v012,t.v020,t.v021,t.v030,t.v100,t.v101,t.v102,t.v110,t.v111,t.v120,t.v200,t.v201,t.v210,t.v300⟩
 | 2=>⟨0,0,0,0,0,t.v000,t.v001,t.v002,t.v003,t.v010,t.v011,t.v012,t.v020,t.v021,t.v030,0,0,0,0,t.v100,t.v101,t.v102,t.v110,t.v111,t.v120,0,0,0,t.v200,t.v201,t.v210,0,0,t.v300,0⟩
 | 3=>⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,t.v000,t.v001,t.v002,t.v010,t.v011,t.v020,0,0,0,t.v100,t.v101,t.v110,0,0,t.v200,0⟩
 | 4=>⟨0,t.v000,t.v001,t.v002,t.v003,0,t.v010,t.v011,t.v012,0,t.v020,t.v021,0,t.v030,0,0,t.v100,t.v101,t.v102,0,t.v110,t.v111,0,t.v120,0,0,t.v200,t.v201,0,t.v210,0,0,t.v300,0,0⟩
 | 5=>⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,t.v000,t.v001,t.v002,0,t.v010,t.v011,0,t.v020,0,0,t.v100,t.v101,0,t.v110,0,0,t.v200,0,0⟩
 | 6=>⟨0,0,0,0,0,0,t.v000,t.v001,t.v002,0,t.v010,t.v011,0,t.v020,0,0,0,0,0,0,t.v100,t.v101,0,t.v110,0,0,0,0,0,t.v200,0,0,0,0,0⟩
 | 7=>⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,t.v000,t.v001,0,t.v010,0,0,0,0,0,t.v100,0,0,0,0,0⟩
 | _=>Tet.zero
def Tet.rev (t:Tet):Tet :=
 ⟨t.v000,t.v100,t.v200,t.v300,t.v400,t.v010,t.v110,t.v210,t.v310,t.v020,t.v120,t.v220,t.v030,t.v130,t.v040,t.v001,t.v101,t.v201,t.v301,t.v011,t.v111,t.v211,t.v021,t.v121,t.v031,t.v002,t.v102,t.v202,t.v012,t.v112,t.v022,t.v003,t.v103,t.v013,t.v004⟩
lemma IA{P:ℕ->ℕ->ℕ->Prop} (a b c:ℕ) (h:a+b+c<=4) (d:P 0 0 0) (T:P 0 0 1) (G:P 0 0 2) (I:P 0 0 3) (a4:P 0 0 4) (H:P 0 1 0) (e:P 0 1 1) (A:P 0 1 2) (B:P 0 1 3) (Q:P 0 2 0) (W:P 0 2 1) (i:P 0 2 2) (U:P 0 3 0) (V:P 0 3 1) (f:P 0 4 0) (L:P 1 0 0) (J:P 1 0 1) (R:P 1 0 2) (X:P 1 0 3) (b9:P 1 1 0) (S:P 1 1 1) (O:P 1 1 2) (c2:P 1 2 0) (C:P 1 2 1) (M:P 1 3 0) (Z:P 2 0 0) (N:P 2 0 1) (F:P 2 0 2) (D:P 2 1 0) (K:P 2 1 1) (E:P 2 2 0) (d1:P 3 0 0) (d2:P 3 0 1) (g:P 3 1 0) (Y:P 4 0 0):P a b c :=
 match a with
 | 0=>match b with
  | 0=>match c with | 0=>d | 1=>T | 2=>G | 3=>I | 4=>a4 | _+5=>by omega
  | 1=>match c with | 0=>H | 1=>e | 2=>A | 3=>B | _+4=>by omega
  | 2=>match c with | 0=>Q | 1=>W | 2=>i | _+3=>by omega
  | 3=>match c with | 0=>U | 1=>V | _+2=>by omega
  | 4=>match c with | 0=>f | _+1=>by omega
  | _+5=>by omega
 | 1=>match b with
  | 0=>match c with | 0=>L | 1=>J | 2=>R | 3=>X | _+4=>by omega
  | 1=>match c with | 0=>b9 | 1=>S | 2=>O | _+3=>by omega
  | 2=>match c with | 0=>c2 | 1=>C | _+2=>by omega
  | 3=>match c with | 0=>M | _+1=>by omega
  | _+4=>by omega
 | 2=>match b with
  | 0=>match c with | 0=>Z | 1=>N | 2=>F | _+3=>by omega
  | 1=>match c with | 0=>D | 1=>K | _+2=>by omega
  | 2=>match c with | 0=>E | _+1=>by omega
  | _+3=>by omega
 | 3=>match b with
  | 0=>match c with | 0=>d1 | 1=>d2 | _+2=>by omega
  | 1=>match c with | 0=>g | _+1=>by omega
  | _+2=>by omega
 | 4=>match b with
  | 0=>match c with | 0=>Y | _+1=>by omega
  | _+1=>by omega
 | _+5=>by omega
lemma Tet.get_eq_zero_of_gt (t:Tet) (a b c:ℕ) (h:4<a+b+c):t.get a b c=0:=by
 unfold Tet.get;rcases a with _|_|_|_|_|a<;>try rfl
 all_goals rcases b with _|_|_|_|_|b<;>try rfl
 all_goals rcases c with _|_|_|_|_|c<;>first | rfl | omega
lemma Tet.get_zero (a b c:ℕ):Tet.zero.get a b c=0:=by by_cases h:a+b+c<=4;apply IA (P:=λ a b c=>Tet.zero.get a b c=0) a b c h<;>rfl;exact Tet.get_eq_zero_of_gt _ a b c (by omega)
abbrev Xh:=@Tet.get_zero
lemma Tet.get_add (x y:Tet) (a b c:ℕ):(x.add y).get a b c=x.get a b c+y.get a b c:=by by_cases h:a+b+c<=4;apply IA (P:=λ a b c=>(x.add y).get a b c=x.get a b c+y.get a b c) a b c h<;>rfl;simp[Tet.get_eq_zero_of_gt _ a b c (by omega)]
abbrev Xg:=@Tet.get_add
lemma R5(A B C a b c:ℕ):(if (A==a&&B==b&&C==c)=true then (1:ℕ) else 0)=if A=a/\B=b/\C=c then 1 else 0:=by simp only[Vb,VI,VN]
lemma Tet.get_unit (A B C a b c:ℕ) (D:a+b+c<=4):(Tet.unit A B C).get a b c=if A=a/\B=b/\C=c then 1 else 0:=by apply IA (P:=λ a b c=>(Tet.unit A B C).get a b c=if A=a/\B=b/\C=c then 1 else 0) a b c D<;>exact R5 _ _ _ _ _ _
lemma Tet.get_shift (A:ℕ) (C:A<8) (t:Tet) (a b c:ℕ) (B:a+b+c<=4): (t.shift A).get a b c=if (BW A 0).toNat<=a/\(BW A 1).toNat<=b/\(BW A 2).toNat<=c then t.get (a-(BW A 0).toNat) (b-(BW A 1).toNat) (c-(BW A 2).toNat) else 0:=by
 rcases A with _|_|_|_|_|_|_|_|A;simp[BW,Tet.shift];all_goals try omega
 all_goals apply IA (P:=λ a b c=>(t.shift _).get a b c=if (BW _ 0).toNat<=a/\(BW _ 1).toNat<=b/\(BW _ 2).toNat<=c then t.get (a-(BW _ 0).toNat) (b-(BW _ 1).toNat) (c-(BW _ 2).toNat) else 0) a b c B<;>rfl
lemma Tet.get_rev (t:Tet) (a b c:ℕ):t.rev.get a b c=t.get c b a:=by by_cases h:a+b+c<=4;apply IA (P:=λ a b c=>t.rev.get a b c=t.get c b a) a b c h<;>rfl;rw[Tet.get_eq_zero_of_gt _ a b c (by omega),Tet.get_eq_zero_of_gt _ c b a (by omega)]
structure Vec26 (α:Type) where
 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25:α)
abbrev Xj:=Vec26
def Vec26.get {α:Type} (v:Xj α):ℕ->α
 | 0=>v.s0 | 1=>v.s1 | 2=>v.s2 | 3=>v.s3 | 4=>v.s4 | 5=>v.s5 | 6=>v.s6 | 7=>v.s7 | 8=>v.s8 | 9=>v.s9 | 10=>v.s10 | 11=>v.s11 | 12=>v.s12
 | 13=>v.s13 | 14=>v.s14 | 15=>v.s15 | 16=>v.s16 | 17=>v.s17 | 18=>v.s18 | 19=>v.s19 | 20=>v.s20 | 21=>v.s21 | 22=>v.s22 | 23=>v.s23 | 24=>v.s24 | _=>v.s25
def Vec26.ofFn {α:Type} (f:ℕ->α):Xj α :=
 ⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14,f 15,f 16,f 17,f 18,f 19,f 20,f 21,f 22,f 23,f 24,f 25⟩
lemma Vec26.get_ofFn {α:Type} (f:ℕ->α) {k:ℕ} (A:k<26):(Vec26.ofFn f).get k=f k:=by interval_cases k<;>rfl
abbrev Xc:=@Vec26.get_ofFn
def Vec26.zeroTet:Xj Tet:=Vec26.ofFn λ _=>Tet.zero
def Vec26.addTet (x y:Xj Tet):Xj Tet:=Vec26.ofFn λ k=>(x.get k).add (y.get k)
lemma Vec26.get_addTet (x y:Xj Tet) {k:ℕ} (A:k<26) (a b c:ℕ):((Vec26.addTet x y).get k).get a b c=(x.get k).get a b c+(y.get k).get a b c:=by rw[Vec26.addTet,Xc _ A,Xg]
def D7(c:ℕ):ℕ :=
 let C:=BW c 0;let A:=BW c 1;let B:=BW c 2
 (if C != A then 1 else 0)+(if A != C&&A != B then 2 else 0)+(if B != A then 4 else 0)
def Bx:ℕ->ℕ
 | 0=>0 | 1|2=>1 | 3|4|5|6|7|8|9|10=>2 | 11|12=>3 | 13|14=>4 | 15|16|17|18|19|20|21|22=>5 | 23|24=>6 | _=>7
def Bw:ℕ->ℕ
 | 0|1|3|11|13|15|23=>0 | 2|4|16|24=>1 | 5|17=>2 | 6|18=>3 | 7|12|14|19=>4 | 8|20=>5 | 9|21=>6 | 10|22=>7 | _=>0
abbrev cs:=Bx
abbrev us:=Bw
def Cr(c u:ℕ):ℕ:=match c,u with
 | 0,0=>0 | 1,0=>1 | 1,1=>2 | 2,0=>3 | 2,1=>4 | 2,2=>5 | 2,3=>6 | 2,4=>7 | 2,5=>8 | 2,6=>9 | 2,7=>10 | 3,0=>11 | 3,4=>12
 | 4,0=>13 | 4,4=>14 | 5,0=>15 | 5,1=>16 | 5,2=>17 | 5,3=>18 | 5,4=>19 | 5,5=>20 | 5,6=>21 | 5,7=>22 | 6,0=>23 | 6,1=>24 | 7,0=>25 | _,_=>0
lemma DZ(c u:ℕ):Cr c u<26:=by unfold Cr;split<;>decide
lemma FA(c u:ℕ) (B:c<8) (C:u<8) (A:(u&&&D7 c)=u):cs (Cr c u)=c/\us (Cr c u)=u :=
 (by decide:∀c u:Fin 8,(u.1&&&D7 c.1)=u.1->cs (Cr c.1 u.1)=c.1/\us (Cr c.1 u.1)=u.1) ⟨c,B⟩ ⟨u,C⟩ A
lemma E0(k:ℕ) (A:k<26):Cr (cs k) (us k)=k/\cs k<8/\us k<8/\(us k&&&D7 (cs k))=us k :=
 (by decide:∀k:Fin 26,Cr (cs k.1) (us k.1)=k.1/\cs k.1<8/\us k.1<8/\(us k.1&&&D7 (cs k.1))=us k.1) ⟨k,A⟩
def Er(i:Fin 3) (p c:ℕ) (b:Bool):ℕ :=
 let B:=(BW p 0==BW c 0)||(BW c 1==BW c 0)||(i.1==0&&b==BW c 0);let C:=(BW p 1==BW c 1)||(BW c 0==BW c 1)||(BW c 2==BW c 1)||(i.1==1&&b==BW c 1);let A:=(BW p 2==BW c 2)||(BW c 1==BW c 2)||(i.1==2&&b==BW c 2)
 (if B then 0 else 1)+(if C then 0 else 2)+(if A then 0 else 4)
lemma Lv(x k:ℕ):BW x k=x.testBit k:=by rw[BW,XU,Nat.shiftRight_eq_div_pow];exact Bool.eq_iff_iff.mpr (by simp)
lemma RA(B C A:Bool) (r:Fin 3):BW ((if B then 0 else 1)+(if C then 0 else 2)+(if A then 0 else 4)) r.1=match r with | ⟨0,_⟩=>!B | ⟨1,_⟩=>!C | ⟨2,_⟩=>!A:=by fin_cases r<;>cases B<;>cases C<;>cases A<;>decide
lemma Tf(c:ℕ):D7 c=(if !(BW c 0 != BW c 1) then 0 else 1)+(if !(BW c 1 != BW c 0&&BW c 1 != BW c 2) then 0 else 2)+(if !(BW c 2 != BW c 1) then 0 else 4):=by unfold D7;cases BW c 0<;>cases BW c 1<;>cases BW c 2<;>rfl
lemma Ss{x k:ℕ} (A:x<8) (B:3<=k):x.testBit k=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le A (Nat.pow_le_pow_right (by decide:0<2) B))
lemma LK(i:Fin 3) (p c:ℕ) (b:Bool) (F:p<8) (E:c<8):Er i p c b<8/\(Er i p c b&&&D7 c)=Er i p c b:=by
 have A:Er i p c b<8:=by dsimp only[Er];split_ifs<;>omega
 refine⟨A,XG λ k=>?_⟩;rw[Wu]
 by_cases C:k<3
 · rw[<-Lv,<-Lv];have D:BW (Er i p c b) k=_:=RA _ _ _ ⟨k,C⟩;have B:=RA (!(BW c 0 != BW c 1)) (!(BW c 1 != BW c 0&&BW c 1 != BW c 2)) (!(BW c 2 != BW c 1)) ⟨k,C⟩;rw[<-Tf]at B;rw[D,B];interval_cases k<;>dsimp only<;>cases BW c 0<;>cases BW c 1<;>cases BW c 2<;>simp
 · simp[Ss (k:=k) A (by omega)]
def CL(i:Fin 3) (b e:Bool) (d:Xj Tet):Xj Tet :=
 Vec26.ofFn λ s=>if e&&(BW (cs s) i.1 != b) then Tet.zero else
  ((List.range 26).foldl (λ a p=>if (us p&&&(cs p ^^^ cs s))==0&&Er i (cs p) (cs s) b==us s then a.add (d.get p) else a) Tet.zero).shift (cs s)
def FW(i:Fin 3) (L A:ℕ) (b e:Bool):Xj Tet :=
 Vec26.ofFn λ s=>if (A&&&(L ^^^ cs s))==0&&(!e||BW (cs s) i.1==b)&&Er i L (cs s) b==us s then
  Tet.unit (BW (cs s) 0).toNat (BW (cs s) 1).toNat (BW (cs s) 2).toNat else Tet.zero
def B3(d:Xj Tet) (R A:ℕ):Tet :=
 (List.range 26).foldl (λ a s=>if ((us s|||A)&&&(cs s ^^^ R))==0 then a.add (d.get s) else a) Tet.zero
def C4(i:Fin 3) (L A:ℕ):List (Bool×Bool)->Xj Tet
 | []=>Vec26.zeroTet | (b,e)::t=>t.foldl (λ d p=>CL i p.1 p.2 d) (FW i L A b e)
def Db{m:ℕ} (S:Fin 3->Fin m->Bool) (r:Fin 3):ℕ:=∑j:Fin m,(S r j).toNat
abbrev IT{m:ℕ} (i:Fin 3) (L:Fin 8) (A:Fin m->Bool) (S:Fin 3->Fin m->Bool) (r:Fin 3) (j:Fin m) (R:Prop):Prop :=
 (∃_:r.1>0,S ⟨r.1-1,by omega⟩ j=S r j)\/(∃_:r.1<2,S ⟨r.1+1,by omega⟩ j=S r j) \/
 (r=i/\A j=S r j)\/((if h:j.1=0 then BW L.1 r.1 else S r ⟨j.1-1,by omega⟩)=S r j)\/R
abbrev KB{m:ℕ} (hm:1<=m) (i:Fin 3) (L:Fin 8) (A:Fin m->Bool) (S:Fin 3->Fin m->Bool) (r:Fin 3):Prop :=
 (∃_:r.1>0,S ⟨r.1-1,by omega⟩ ⟨m-1,by omega⟩=S r ⟨m-1,by omega⟩) \/
 (∃_:r.1<2,S ⟨r.1+1,by omega⟩ ⟨m-1,by omega⟩=S r ⟨m-1,by omega⟩) \/
 (r=i/\A ⟨m-1,by omega⟩=S r ⟨m-1,by omega⟩) \/
 ((if h:m-1=0 then BW L.1 r.1 else S r ⟨m-2,by omega⟩)=S r ⟨m-1,by omega⟩)
def E7{m:ℕ} (i:Fin 3) (L C R D:Fin 8) (A E:Fin m->Bool) (S:Fin 3->Fin m->Bool):Prop :=
 (∀r:Fin 3,BW C.1 r.1=true->∀B:0 < m,S r ⟨0,B⟩=BW L.1 r.1) /\
 (∀r:Fin 3,BW D.1 r.1=true->∀B:0 < m,S r ⟨m-1,by omega⟩=BW R.1 r.1) /\
 (∀j:Fin m,E j=true->S i j=A j) /\
 (∀(r:Fin 3) (j:Fin m),IT i L A S r j ((if h:j.1+1=m then BW R.1 r.1 else S r ⟨j.1+1,by omega⟩)=S r j))
def Pk{m:ℕ} (hm:1<=m) (i:Fin 3) (L C:Fin 8) (A B:Fin m->Bool) (D E:ℕ) (S:Fin 3->Fin m->Bool):Prop :=
 (∀r:Fin 3,BW C.1 r.1=true->S r ⟨0,by omega⟩=BW L.1 r.1) /\
 (∀j:Fin m,B j=true->S i j=A j) /\
 (∀(r:Fin 3) (j:Fin m) (hj:j.1+1 < m),IT i L A S r j (S r ⟨j.1+1,hj⟩=S r j)) /\
 (JH λ r=>S r ⟨m-1,by omega⟩).1=D/\(∀r:Fin 3,BW E r.1=false↔KB hm i L A S r)
lemma LL{m:ℕ} {hm:1<=m} {i L ib S r} {P:Prop}:IT i L ib S r ⟨m-1,by omega⟩ P↔KB hm i L ib S r\/P:=by
 have B:((if h:m-1=0 then BW L.1 r.1 else S r ⟨m-1-1,by omega⟩)=S r ⟨m-1,by omega⟩)↔((if h:m-1=0 then BW L.1 r.1 else S r ⟨m-2,by omega⟩)=S r ⟨m-1,by omega⟩):=by by_cases A:m-1=0;simp[A];simp only[A,↓reduceDIte,show (⟨m-1-1,by omega⟩:Fin m)=⟨m-2,by omega⟩ from Uf (by dsimp;omega)]
 simp only[IT,KB,B];tauto
lemma HH(m a b:ℕ) (hm:m<8) (F:a<8) (E:b<8):(m&&&(a ^^^ b))=0↔∀r:Fin 3,BW m r.1=true->BW a r.1=BW b r.1:=by
 refine⟨λ h r B=>?_,λ h=>XG λ k=>?_⟩
 · have C:=congrArg (·.testBit r.1) h;rw[Wu,W3,XV,<-Lv,<-Lv,<-Lv,B,XH]at C;cases H:BW a r.1<;>cases G:BW b r.1<;>simp_all
 · simp only[Wu,W3,XV];by_cases D:k<3;simp only[<-Lv];cases A:BW m k;rfl;simp[h ⟨k,D⟩ A];simp[Ss (k:=k) hm (by omega)]
lemma Hg(i:Fin 3) (p c:ℕ) (b:Bool) (C:p<8) (B:c<8) (r:Fin 3): BW (Er i p c b) r.1=false↔(∃_:r.1>0,BW c (r.1-1)=BW c r.1)\/(∃_:r.1<2,BW c (r.1+1)=BW c r.1)\/(r=i/\b=BW c r.1)\/BW p r.1=BW c r.1:=by have A:BW (Er i p c b) r.1=_:=RA _ _ _ r;rw[A];fin_cases r<;>fin_cases i<;>simp<;>tauto
lemma Sf(c u:ℕ) (B:u<8) (h:∀r:Fin 3,BW u r.1=true->BW (D7 c) r.1=true):(u&&&D7 c)=u:=by refine XG λ k=>?_;rw[Wu];by_cases C:k<3;simp only[<-Lv];cases A:BW u k;rfl;simp[h ⟨k,C⟩ A];simp[Ss (k:=k) B (by omega)]
lemma Ta(c:ℕ) (r:Fin 3):BW (D7 c) r.1=true↔¬((r.1>0/\BW c (r.1-1)=BW c r.1)\/(r.1<2/\BW c (r.1+1)=BW c r.1)):=by have A:=RA (!(BW c 0 != BW c 1)) (!(BW c 1 != BW c 0&&BW c 1 != BW c 2)) (!(BW c 2 != BW c 1)) r;rw[<-Tf]at A;rw[A];fin_cases r<;>cases BW c 0<;>cases BW c 1<;>cases BW c 2<;>simp
lemma T7(x y:ℕ) (A:x<8) (B:y<8):(x|||y)<8:=Nat.or_lt_two_pow (n:=3) A B
lemma Pl(x y:ℕ) (r:Fin 3):BW (x|||y) r.1=(BW x r.1||BW y r.1):=by simp only[Lv,Nat.testBit_or]
lemma FX(P:ℕ->Bool) (f:ℕ->Tet) (a b c:ℕ): ((List.range 26).foldl (λ A s=>if P s then A.add (f s) else A) Tet.zero).get a b c = ∑s:Fin 26,if P s.1 then (f s.1).get a b c else 0:=by
 have B (L:List ℕ) (i:Tet):(L.foldl (λ A s=>if P s then A.add (f s) else A) i).get a b c=i.get a b c+(L.map λ s=>if P s then (f s).get a b c else 0).sum:=by induction L generalizing i with | nil=>simp | cons x xs ih=>simp only[Ux,Uq,Uw];cases P x<;>(simp[ih,Xg];try omega)
 rw[B,Xh,Vv,Fin.sum_univ_def,show List.range 26=(List.finRange 26).map Fin.val by decide,Up];rfl
lemma H7{a b:Bool} (h:a=false↔b=false):a=b:=by cases a<;>cases b<;>simp_all
lemma Oi{α:Type*} [Fintype α] {p:α->Prop} [DecidablePred p] {x:α}:x∈univ.filter p↔p x:=by simp
lemma Mq{α:Type*} [Fintype α] {p:α->Prop} [DecidablePred p] (h:∀x,¬p x):0=(univ.filter p).card:=(card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr λ x A=>h x (Oi.mp A))).symm
lemma Tg{x y:ℕ} (C:x<8) (D:y<8) (h:∀r:Fin 3,BW x r.1=BW y r.1):x=y:=by have A:=Kg ⟨x,C⟩;have B:=Kg ⟨y,D⟩;rw[show (λ r:Fin 3=>BW x r.1)=λ r=>BW y r.1 from funext h]at A;exact congrArg Fin.val (A.symm.trans B)
lemma JU{f:Fin 3->Bool} {c:ℕ} (h:(JH f).1=c) (r:Fin 3):f r=BW c r.1:=by simpa[Kf] using congrArg (λ x=>BW x r.1) h
lemma SH(i:Fin 3) (p c u:ℕ) (b:Bool) (B:p<8) (A:c<8) (C:u<8) (h:∀r:Fin 3,BW u r.1=false↔(∃_:r.1>0,BW c (r.1-1)=BW c r.1)\/(∃_:r.1<2,BW c (r.1+1)=BW c r.1)\/(r=i/\b=BW c r.1)\/BW p r.1=BW c r.1): Er i p c b=u:=Tg (LK i p c b B A).1 C λ r=>H7 <| (Hg i p c b B A r).trans (h r).symm
abbrev RS{m:ℕ} (S:Fin 3->Fin m->Bool) a b c:=Db S 0=a/\Db S 1=b/\Db S 2=c
abbrev f1(s:List (Bool×Bool)) (j:Fin s.length):=(s[j.1]'j.isLt).1
abbrev f2(s:List (Bool×Bool)) (j:Fin s.length):=(s[j.1]'j.isLt).2
abbrev PS:=@Pk
abbrev VS:=@E7
abbrev Oj:=C4
lemma Pm{α:Type*} [Fintype α] [DecidableEq α] {P:α->Prop} {Q:Fin 26->α->Prop} [DecidablePred P] [∀i,DecidablePred (Q i)] (D:∀x,P x->∃i,Q i x) (E:∀i j x,Q i x->Q j x->i=j): ∑i:Fin 26,(univ.filter λ x=>P x/\Q i x).card=(univ.filter P).card:=by rw[<-WW];congr 1;ext x;simp only[WX,V5,VD,Oi];exact⟨λ⟨_,h,_⟩=>h,λ h=>let ⟨i,hi⟩:=D x h;⟨i,h,hi⟩⟩;intro i _ j _ B;dsimp only[Function.onFun];rw[WR];intro x C A;rw[Oi]at C A;exact B (E i j x C.2 A.2)
open Classical in
lemma SI{m:ℕ} (hm:1<=m) (i:Fin 3) (L:Fin 8) (G:Fin m->Bool) (S:Fin 3->Fin m->Bool): ∃p:Fin 26,(JH λ r=>S r ⟨m-1,by omega⟩).1=cs p.1/\∀r:Fin 3,BW (us p.1) r.1=false↔KB hm i L G S r:=by
 let f r:=S r ⟨m-1,by omega⟩;let A:=(JH f).1;let F r:=decide (KB hm i L G S r);let D:=(JH λ r=>!F r).1
 have E:=FA A D (JH _).isLt (JH _).isLt <| Sf A D (JH _).isLt λ r B=>by
  have C:∀H:Fin 3,BW A H.1=f H:=Kf f;rw[Kf,W4]at B;simp only[F,KB,VG,not_or]at B;rw[Ta];rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
  · exact B.1 ⟨h1,by change f ⟨r.1-1,by omega⟩=f r;rw[<-C _,<-C r];exact h2⟩
  · exact B.2.1 ⟨h1,by change f ⟨r.1+1,by omega⟩=f r;rw[<-C _,<-C r];exact h2⟩
 exact⟨⟨Cr A D,DZ A D⟩,E.1.symm,λ r=>by rw[E.2,Kf];simp only[Bool.not_eq_false',F,decide_eq_true_eq]⟩
lemma SJ{A B:Fin 26} {c:ℕ} {P:Fin 3->Prop} (E:c=cs A.1) (D:c=cs B.1) (C:∀r:Fin 3,BW (us A.1) r.1=false↔P r) (u2:∀r:Fin 3,BW (us B.1) r.1=false↔P r):A=B:=by have s1:=E0 A.1 A.isLt;have s2:=E0 B.1 B.isLt;exact Uf (by rw[<-s1.1,<-s2.1,<-E,<-D,Tg s1.2.2.1 s2.2.2.1 λ r=>H7 ((C r).trans (u2 r).symm)])
open Classical in
lemma GA(C:Fin 3) (L T:Fin 8) (N:List (Bool×Bool)) (hs:1<=N.length) (H:ℕ) (hi:H<26) (a b c:ℕ) (Z:a+b+c<=4): ((Oj C L.1 T.1 N).get H).get a b c = (univ.filter (λ S:Fin 3->Fin N.length->Bool=>PS hs C L T (f1 N) (f2 N) (cs H) (us H) S/\RS S a b c)).card:=by
 have mx:=HH;induction N using List.reverseRecOn generalizing H a b c with
 | nil=>simp at hs
 | append_singleton p x ih=>
  rcases x with⟨O,n⟩;cases p with
  | nil=>
   simp only[List.nil_append,Oj,C4,List.foldl_nil,FW];rw[Xc _ hi];have B:=E0 H hi;set X:=cs H;set u0:=us H;split_ifs with hc
   · simp only[Vb,Vj,W4,VI]at hc;rcases hc with⟨⟨Aj,Q⟩,hu0⟩;rw[Tet.get_unit _ _ _ a b c Z];split_ifs with P
     · symm;rw[card_eq_one];refine⟨λ r _=>BW X r.1,?_⟩;ext S;simp only[Oi,V8];refine⟨λ⟨⟨_,_,_,A,_⟩,_⟩=>funext λ r=>funext λ j=>by rw[show j=⟨0,by simp⟩ from Uf (by have:=j.isLt;simp only[XW]at this;dsimp;omega)];exact JU A r,?_⟩
       rintro rfl;refine⟨⟨λ r U=>((mx T.1 L.1 X T.isLt L.isLt B.2.1).mp Aj r U).symm,λ j J=>?_,λ _ _ J=>by simp at J,congrArg Fin.val (Kg ⟨X,B.2.1⟩),λ r=>?_⟩,by simp[Db,P.1],by simp[Db,P.2.1],by simp[Db,P.2.2]⟩
       · have V:j.1=0:=by have:=j.isLt;simp only[XW]at this;omega
         simp only[f1,f2,V,List.getElem_cons_zero]at J ⊢;rcases Q with hf|he;simp[hf]at J;exact he
       · rw[<-hu0,Hg C L.1 X O L.isLt B.2.1 r];simp only[KB,f1,XW,Nat.sub_self,↓reduceDIte,List.getElem_cons_zero]
     · exact Mq λ S ⟨⟨_,_,_,A,_⟩,ha,m,hc⟩=>P <| by
        have R (r:Fin 3):S r 0=BW X r.1:=JU A r;exact⟨by simpa[Db,R] using ha,by simpa[Db,R] using m,by simpa[Db,R] using hc⟩
   · rw[Xh];exact Mq λ S ⟨⟨g,Q,_,A,Z⟩,_⟩=>hc <| by
      have m (r:Fin 3):S r 0=BW X r.1:=JU A r;simp only[Vb,Vj,W4,VI];refine⟨⟨(mx T.1 L.1 X T.isLt L.isLt B.2.1).mpr λ r U=>(m r ▸ g r U).symm,?_⟩,SH C L.1 X u0 O L.isLt B.2.1 B.2.2.1 λ r=>by simpa[KB,f1,m] using Z r⟩
      cases Ah:n;left;rfl;right;rw[<-m C];exact Q 0 (by simpa[f2] using Ah)
  | cons p0 ps=>
   have o:1<=(p0::ps).length:=by simp
   have P:Oj C L.1 T.1 ((p0::ps)++[(O,n)])=CL C O n (Oj C L.1 T.1 (p0::ps)):=by simp[Oj,C4,W5]
   generalize (p0::ps)=p at hs ih o P ⊢;set E:=p++[(O,n)];have hl:E.length=p.length+1:=by simp[E]
   have e:E.length-1=p.length:=(by omega);have AL:E.length-2=p.length-1:=by omega
   let G:=Fin 3->Fin E.length->Bool;have d {k:ℕ} (hk:k<p.length):E[k]'(by omega)=p[k]:=List.getElem_append_left hk
   have W:E[p.length]'(by omega)=(O,n):=by simp[E]
   rw[P,CL,Xc _ hi];have B:=E0 H hi;set D:=cs H;set nu:=us H;have hB {S:G} (A:(JH λ r=>S r ⟨E.length-1,by omega⟩).1=D) (r:Fin 3):S r ⟨p.length,by omega⟩=BW D r.1:=by simpa only[e] using JU A r
   by_cases K:(n&&(BW D C.1 != O))=true
   · simp only[K,↓reduceIte,Xh]
     exact Mq λ S ⟨⟨_,Q,_,A,_⟩,_⟩=>by
      simp only[Vb,bne_iff_ne]at K;have g:=Q ⟨p.length,hl.symm ▸ Nat.lt_succ_self _⟩ (by simpa[f2,W] using K.1);rw[hB A C]at g;exact K.2 (by simpa[f1,W] using g)
   · simp only[K,Va,↓reduceIte];rw[Tet.get_shift D B.2.1 _ a b c Z];set b0:=(BW D 0).toNat;set b1:=(BW D 1).toNat;set b2:=(BW D 2).toNat;by_cases AI:b0<=a/\b1<=b/\b2<=c
     · simp only[AI];rw[FX];let rS (S:G) r (j:Fin p.length):=S r ⟨j.1,by omega⟩
       have Af (q:Fin 26):
        (if ((us q.1&&&(cs q.1 ^^^ D))==0&&Er C (cs q.1) D O==nu)=true then ((Oj C L.1 T.1 p).get q.1).get (a-b0) (b-b1) (c-b2) else 0) =
        (univ.filter λ S:G=>(PS hs C L T (f1 E) (f2 E) D nu S/\RS S a b c) /\
         (JH λ r=>rS S r ⟨p.length-1,by omega⟩).1=cs q.1/\∀r:Fin 3,BW (us q.1) r.1=false↔KB o C L (f1 p) (rS S) r).card:=by
        have l:=E0 q.1 q.isLt;set w:=cs q.1;set pu:=us q.1
        have hR (S:G) (F:Fin 3->Fin p.length->Bool) (h2:∀r j,rS S r j=F r j) (h3:∀r,S r ⟨p.length,by omega⟩=BW D r.1):
         RS S a b c↔RS F (a-b0) (b-b1) (c-b2):=by
         have u (r:Fin 3):Db S r=Db F r+(BW D r.1).toNat:=by
          simp only[Db];rw[show ∑j:Fin E.length,(S r j).toNat = ∑j:Fin (p.length+1),(S r ⟨j.1,by omega⟩).toNat from sum_equiv (finCongr hl) (λ _=>by simp) (λ _ _=>rfl),Fin.sum_univ_castSucc]
          exact congrArg₂ (·+·) (V3 rfl λ j _=>congrArg Bool.toNat (h2 r j)) (congrArg Bool.toNat (h3 r))
         have:=u 0;have:=u 1;have:=u 2;simp only[RS,Uh,Ui,Uj]at *;omega
        by_cases i:((pu&&&(w ^^^ D))==0&&Er C w D O==nu)=true
        · simp only[i,↓reduceIte];simp only[Vb,VI]at i;rw[ih o q.1 q.isLt _ _ _ (by omega)]
          let I (F:Fin 3->Fin p.length->Bool) r (j:Fin E.length):=if h:j.1<p.length then F r ⟨j.1,h⟩ else BW D r.1;refine Wk (λ F _=>I F) ?_ (λ S1 _ S2 _ Ae=>funext λ r=>funext λ j=>by simpa[I,j.isLt] using Vl (Vl Ae r) ⟨j.1,by omega⟩) ?_
          · intro F AK;rw[Oi]at AK ⊢;rcases AK with⟨⟨AZ,Aa,AW,AJ,AO⟩,hrs'⟩;have v:=JU AJ;have hE:rS (I F)=F:=funext λ r=>funext λ j=>by simp[rS,I,j.isLt]
            refine⟨⟨⟨λ r U=>by simpa[I,show 0<p.length by omega] using AZ r U,λ j J=>?_,λ r j J=>?_,by dsimp only[I];simp only[e,lt_self_iff_false,↓reduceDIte];exact congrArg Fin.val (Kg ⟨D,B.2.1⟩),λ r=>?_⟩,(hR (I F) F (λ r j=>Vl (Vl hE r) j) (λ r=>by simp[I])).mpr hrs'⟩,by simpa[hE] using AJ,by simpa[hE] using AO⟩
            · dsimp only[I,f1,f2]at J ⊢;by_cases M:j.1<p.length
              · simp only[M,↓reduceDIte,d M]at J ⊢;exact Aa ⟨j.1,M⟩ J
              · simp only[M,↓reduceDIte];simp only[show j.1=p.length by omega,W]at J ⊢;simp only[Vb,bne_iff_ne,not_and,not_not]at K;exact K J
            · by_cases M:j.1+1<p.length
              · have R:j.1<p.length:=by omega
                simp only[IT,I,f1,R,M,↓reduceDIte,d R];by_cases V:j.1=0<;>simpa[IT,V,R,show j.1-1<p.length by omega] using AW r ⟨j.1,R⟩ M
              · have AM:j.1=p.length-1:=(by omega);have R:j.1<p.length:=(by omega);have AP:¬(j.1+1<p.length):=by omega
                have Ag:IT C L (f1 E) (I F) r j (I F r ⟨j.1+1,J⟩=I F r j)↔IT C L (f1 p) F r ⟨p.length-1,by omega⟩ (BW D r.1=F r ⟨p.length-1,by omega⟩):=by
                 have y:f1 E j=f1 p ⟨p.length-1,by omega⟩:=by dsimp only[f1];rw[d R];simp[AM]
                 dsimp only[IT,I];rw[y];simp only[R,AP,show j.1-1<p.length by omega,↓reduceDIte];simp only[AM]
                rw[Ag,LL (hm:=o)];by_cases AN:BW pu r.1=false;exact .inl ((AO r).mp AN);exact .inr (by rw[v r];exact ((mx _ _ _ l.2.2.1 l.2.1 B.2.1).mp i.1 r (Vk AN)).symm)
            · dsimp only[KB,I,f1];simp only[e,AL,lt_self_iff_false,↓reduceDIte,show p.length≠0 by omega,show p.length-1<p.length by omega,W,v]
              rw[<-i.2,Hg C w D O l.2.1 B.2.1 r]
          · intro S hS;rw[Oi]at hS;rcases hS with⟨⟨⟨g,Q,s,A,Z⟩,hrs'⟩,hpcp,hup⟩;have Y:=hB A;refine⟨rS S,Oi.mpr ⟨⟨λ r U=>g r U,λ j J=>?_,λ r j J=>?_,hpcp,hup⟩,(hR S (rS S) (λ _ _=>rfl) Y).mp hrs'⟩,funext λ r=>funext λ j=>?_⟩
            · simpa[rS,f1,f2,d j.isLt] using Q ⟨j.1,by omega⟩ (by simpa[f2,d j.isLt] using J)
            · rcases j with⟨jv,AX⟩;have z:=s r ⟨jv,by omega⟩ (by omega);simp only[IT,f1,d AX]at z;dsimp only[IT,rS];by_cases V:jv=0<;>simp only[V,↓reduceDIte]at z ⊢<;>exact z
            · by_cases M:j.1<p.length;simp[I,rS,M];simp[I,show j=⟨p.length,by omega⟩ from Uf (by dsimp;omega),Y r]
        · simp only[i,Va,↓reduceIte]
          exact Mq λ S ⟨⟨⟨_,_,s,A,Z⟩,_⟩,hpcp,hup⟩=>i <| by
           have v:∀r:Fin 3,S r ⟨p.length-1,by omega⟩=BW w r.1:=JU hpcp
           have Y:=hB A;simp only[Vb,VI];refine⟨(mx _ _ _ l.2.2.1 l.2.1 B.2.1).mpr λ r U=>?_,SH C w D nu O l.2.1 B.2.1 B.2.2.1 λ r=>by simpa[KB,f1,e,AL,show p.length≠0 by omega,W,Y,v] using Z r⟩
           have AY:IT C L (f1 p) (rS S) r ⟨p.length-1,by omega⟩ (S r ⟨p.length,by omega⟩=S r ⟨p.length-1,by omega⟩):=by
            have y:f1 E ⟨p.length-1,by omega⟩=f1 p ⟨p.length-1,by omega⟩:=congrArg Prod.fst (d (show p.length-1<p.length by omega))
            have he:(⟨p.length-1+1,by omega⟩:Fin E.length)=⟨p.length,by omega⟩:=Uf (by dsimp;omega)
            simpa only[IT,rS,y,he] using s r ⟨p.length-1,by omega⟩ (by dsimp;omega)
           have AH:=(LL (hm:=o)).mp AY |>.resolve_left (by rw[<-hup r];simp[U])
           rw[Y r,v r]at AH;exact AH.symm
       simp_rw[Af];exact Pm (λ S _=>SI o C L (f1 p) (rS S)) (λ _ _ _ h2 h3=>SJ h2.1 h3.1 h2.2 h3.2)
     · simp only[AI,↓reduceIte]
       exact Mq λ S ⟨⟨_,_,_,A,_⟩,ha,m,hc⟩=>by
        have t (r:Fin 3):(BW D r.1).toNat<=Db S r:=by rw[<-hB A r];dsimp only[Db];exact Wb (f:=λ j:Fin E.length=>(S r j).toNat) (λ _ _=>Wi _) (V5 (⟨p.length,hl.symm ▸ Nat.lt_succ_self _⟩:Fin E.length))
        have:=t 0;have:=t 1;have:=t 2;simp only[Uh,Ui,Uj]at *;omega
open Classical in
lemma FJ(G:Fin 3) (L H R I:Fin 8) (A:List (Bool×Bool)) (J:1<=A.length) (a b c:ℕ) (F:a+b+c<=4): (B3 (Oj G L.1 H.1 A) R.1 I.1).get a b c = (univ.filter (λ S:Fin 3->Fin A.length->Bool=>VS G L H R I (f1 A) (f2 A) S/\RS S a b c)).card:=by
 rw[B3,FX];have Q:=HH
 have P (q:Fin 26):
  (if (((us q.1|||I.1)&&&(cs q.1 ^^^ R.1))==0)=true then ((Oj G L.1 H.1 A).get q.1).get a b c else 0) =
  (univ.filter λ S:Fin 3->Fin A.length->Bool=>(VS G L H R I (f1 A) (f2 A) S/\RS S a b c)/\PS J G L H (f1 A) (f2 A) (cs q.1) (us q.1) S).card:=by
  have O:=E0 q.1 q.isLt;set X:=cs q.1;set U:=us q.1;have N:=T7 _ _ O.2.2.1 I.isLt;by_cases D:(((U|||I.1)&&&(X ^^^ R.1))==0)=true
  · simp only[D,↓reduceIte];simp only[VI]at D;rw[GA G L H A J q.1 q.isLt a b c F];congr 1;ext S;simp only[Oi];refine⟨λ⟨B,hrs⟩=>⟨⟨?_,hrs⟩,B⟩,λ⟨⟨_,hrs⟩,B⟩=>⟨B,hrs⟩⟩;rcases B with⟨Y,W,T,K,F⟩;have M:=JU K;have hm:=(Q _ _ _ N O.2.1 R.isLt).mp D;refine⟨λ r C _=>Y r C,λ r C _=>by rw[M r];exact hm r (by rw[Pl,C];simp),W,λ r j=>?_⟩
    by_cases E:j.1+1<A.length
    · simpa[IT,show j.1+1≠A.length by omega] using T r j E
    · rw[show j=⟨A.length-1,by omega⟩ from Uf (by dsimp;omega),LL (hm:=J)]
      by_cases B:BW U r.1=false;exact .inl ((F r).mp B)
      exact .inr (by simp only[show A.length-1+1=A.length by omega,↓reduceDIte];rw[M r];exact (hm r (by rw[Pl,Vk B];simp)).symm)
  · simp only[D,Va,↓reduceIte]
    exact Mq λ S ⟨⟨⟨_,hR,_,hn⟩,_⟩,⟨_,_,_,K,F⟩⟩=>D <| beq_iff_eq.mpr <| (Q _ _ _ N O.2.1 R.isLt).mpr λ r C=>by
     have M:=JU K;rw[Pl,Vj]at C;rcases C with B|hnr
     · have E:=(LL (hm:=J)).mp (hn r ⟨A.length-1,by omega⟩) |>.resolve_left (by rw[<-F r];simp[B])
       simp only[show A.length-1+1=A.length by omega,↓reduceDIte]at E;rw[M r]at E;exact E.symm
     · rw[<-M r];exact hR r hnr (by omega)
 simp_rw[P];exact Pm (λ S ⟨hv,_⟩=>let ⟨p,hc,F⟩:=SI J G L (f1 A) S;⟨p,λ r C=>hv.1 r C (by omega),hv.2.2.1,λ r j Z=>by simpa[IT,f1,show j.1+1≠A.length by omega] using hv.2.2.2 r j,hc,F⟩) (λ _ _ _ E V=>SJ E.2.2.2.1 V.2.2.2.1 E.2.2.2.2 V.2.2.2.2)
end
section
open Finset
lemma RK{α:Type*} [Fintype α] {p:α->Prop} [DecidablePred p] {x:α}:x∈univ.filter p↔p x:=by simp
abbrev St:=Xj Tet
abbrev MT:=Fin 26->Tet
abbrev FV:=Fin 26->Xj Tet
abbrev F5:=Fin 5
abbrev Jr:=Fin 26
abbrev Lw:=List.range 26
abbrev c2:=Bx
abbrev u2:=Bw
abbrev M9:=E0
abbrev sv:=CL
abbrev cR:=B3
abbrev b9 c k:=(BW c k).toNat
abbrev tU c:=Tet.unit (b9 c 0) (b9 c 1) (b9 c 2)
abbrev sU c:=b9 c 0+b9 c 1+b9 c 2
abbrev Lx(l:Jr):=FW 2 (c2 l.1) (u2 l.1)
abbrev Ok b e (F:FV):=λ l=>sv 2 b e (F l)
abbrev Ol(t:Tet) k:=∀a b c,a+b+c=k->t.get a b c<2^40
abbrev SK(t:Tet):=∀a b c,a+b+c<=4->t.get a b c<2^18
abbrev Su(F:FV) r d:=∀i:Jr,Ol ((F i).get r) d
abbrev TZ:=Tet.zero
abbrev Pn:=Xh
abbrev NA:=Xg
abbrev SM:=Tet.get_shift
abbrev Hd:=@Vec26.ofFn
abbrev Js:=@Xc
abbrev Fe:=@Uf
abbrev Qy:=@Db
lemma sc{α:Type*} [Fintype α] {f g:α->ℕ} (h:∀x,f x=g x): ∑x,f x = ∑x,g x:=V3 rfl λ x _=>h x
lemma sz{α:Type*} [Fintype α] {f:α->ℕ} (h:∀x,f x=0): ∑x,f x=0:=WK λ x _=>h x
lemma s5{f:F5->ℕ} (x:F5) (h:∀y:F5,y≠x->f y=0): ∑y:F5,f y=f x:=Wd x (λ y _=>h y) (λ h=>absurd (V5 x) h)
lemma Sv{P:F5->Prop} [DecidablePred P] {f:F5->ℕ} (x:F5) (h:∀y,P y->y=x):(∑y,if P y then f y else 0)=if P x then f x else 0:=s5 x λ y n=>VJ λ p=>n (h y p)
lemma Po{f:F5->F5->ℕ} (h:∀a b,f a b=0): ∑a:F5,∑b:F5,f a b=0:=sz λ a=>sz λ b=>h a b
lemma OP:(0:ℕ)<2^40:=W6 Ws
lemma R6:(0:ℕ)<2^36:=W6 Ws
def Da(x:ℕ):ℕ:=(if BW x 0 then 4 else 0)+(if BW x 1 then 2 else 0)+(if BW x 2 then 1 else 0)
lemma FY x:Da x<8:=by unfold Da;split_ifs<;>omega
lemma JV x (r:Fin 3):BW (Da x) r.1=BW x (2-r.1):=by fin_cases r<;>unfold Da<;>cases BW x 0<;>cases BW x 1<;>cases BW x 2<;>decide
lemma He(c u:Fin 8) (h:(u.1&&&D7 c.1)=u.1):(Da u.1&&&D7 (Da c.1))=Da u.1:=by revert c u h;decide
abbrev r8(x:Fin 8):Fin 8:=⟨Da x.1,FY x.1⟩
abbrev vS i L nL R nR (A:List (Bool×Bool)):=E7 i L nL R nR (λ j=>A[j.1].1) (λ j=>A[j.1].2)
open Classical in
lemma Ie(L F R G:Fin 8) (B:List (Bool×Bool)) a b c : (univ.filter λ S:Fin 3->Fin B.length->Bool=>vS 0 L F R G B S/\Qy S 0=a/\Qy S 1=b/\Qy S 2=c).card = (univ.filter λ S:Fin 3->Fin B.length->Bool=>vS 2 (r8 L) (r8 F) (r8 R) (r8 G) B S/\Qy S 0=c/\Qy S 1=b/\Qy S 2=a).card:=by
 let rS (S:Fin 3->Fin B.length->Bool) (r:Fin 3) j:=S ⟨2-r.1,by omega⟩ j
 have f2 {k} (hk:k<3):(⟨2-(2-k),by omega⟩:Fin 3)=⟨k,hk⟩:=Fe (by dsimp;omega)
 have K S:rS (rS S)=S:=funext λ r=>funext λ j=>by simp only[rS,f2 r.isLt]
 have H (i:Fin 3) L' nL' R' nR' S (h:vS i L' nL' R' nR' B S):vS ⟨2-i.1,by omega⟩ (r8 L') (r8 nL') (r8 R') (r8 nR') B (rS S):=by
  rcases h with⟨U,V,P,Q⟩
  refine⟨λ r C D=>by simp only[rS,JV]at C ⊢;exact U ⟨2-r.1,by omega⟩ C D,
   λ r C D=>by simp only[rS,JV]at C ⊢;exact V ⟨2-r.1,by omega⟩ C D,
   λ j T=>by simpa only[rS,f2 i.isLt] using P j T,λ r j=>?_⟩
  have D:=Q ⟨2-r.1,by omega⟩ j;have C:=r.isLt;simp only[rS,r8,JV]
  rcases D with⟨A,E⟩|⟨A,E⟩|⟨A,E⟩|A|A
  · dsimp at A;exact .inr (.inl ⟨by omega,by convert E using 2;exact Fe (by dsimp;omega)⟩)
  · dsimp at A;exact .inl ⟨by omega,by convert E using 2;exact Fe (by dsimp;omega)⟩
  · exact .inr (.inr (.inl ⟨Fe (by have:=congrArg Fin.val A;dsimp at this ⊢;omega),E⟩))
  · exact .inr (.inr (.inr (.inl (by by_cases q:j.1=0<;>simpa[q,JV] using A))))
  · exact .inr (.inr (.inr (.inr (by by_cases q:j.1+1=B.length<;>simpa[q,JV] using A))))
 have O:∀x:Fin 8,r8 (r8 x)=x:=by decide
 refine Wk (λ S _=>rS S) (λ S h=>?_) (λ x _ y _ h=>by rw[<-K x,<-K y,h]) (λ S h=>⟨rS S,?_,K S⟩)
 · rw[RK]at h ⊢;rcases h with⟨N,M,J,I⟩;exact⟨H 0 L F R G S N,I,J,M⟩
 · rw[RK]at h ⊢;rcases h with⟨N,I,J,M⟩;exact⟨by simpa[O] using H 2 (r8 L) (r8 F) (r8 R) (r8 G) S N,M,J,I⟩
lemma Tet.ext_iff (x y:Tet):x=y↔∀a b c,a+b+c<=4->x.get a b c=y.get a b c:=by
 refine⟨by rintro rfl _ _ _ _;rfl,λ h=>?_⟩;have g a b c (hs:a+b+c<=4:=by omega):=h a b c hs;cases x;cases y;simp only[Tet.mk.injEq]
 exact⟨g 0 0 0,g 0 0 1,g 0 0 2,g 0 0 3,g 0 0 4,g 0 1 0,g 0 1 1,g 0 1 2,g 0 1 3,g 0 2 0,g 0 2 1,g 0 2 2,g 0 3 0,g 0 3 1,g 0 4 0,g 1 0 0,g 1 0 1,g 1 0 2,g 1 0 3,g 1 1 0,g 1 1 1,g 1 1 2,g 1 2 0,g 1 2 1,g 1 3 0,g 2 0 0,g 2 0 1,g 2 0 2,g 2 1 0,g 2 1 1,g 2 2 0,g 3 0 0,g 3 0 1,g 3 1 0,g 4 0 0⟩
abbrev Nr:=Tet.ext_iff
lemma Tet.zero_add t:TZ.add t=t:=by rw[Nr];intro a b c _;simp[NA,Pn]
lemma Tet.add_zero (t:Tet):t.add TZ=t:=by rw[Nr];intro a b c _;simp[NA,Pn]
lemma Tet.add_assoc (x y z:Tet):(x.add y).add z=x.add (y.add z):=by rw[Nr];intro a b c _;simp only[NA,W2]
lemma Tet.add_comm (x y:Tet):x.add y=y.add x:=by rw[Nr];intro a b c _;simp only[NA,Vu]
lemma Tet.shift_zero_col (t:Tet):t.shift 0=t:=rfl
lemma Tet.shift_zero nc:TZ.shift nc=TZ:=by match nc with | 0|1|2|3|4|5|6|7=>rfl | _+8=>rfl
lemma Tet.shift_add nc (x y:Tet):(x.add y).shift nc=(x.shift nc).add (y.shift nc):=by
 by_cases h:nc<8;· rw[Nr];intro a b c A;simp only[NA,SM nc h _ a b c A];split_ifs<;>rfl
 rcases nc with _|_|_|_|_|_|_|_|nc;all_goals first | omega | exact (Tet.zero_add TZ).symm
def Vec26.zero:St:=Hd λ _=>TZ
def Vec26.add (u v:St):St:=Hd λ i=>(u.get i).add (v.get i)
lemma Vec26.ext_get {α:Type} (u v:Xj α) (h:∀i<26,u.get i=v.get i):u=v:=by
 have g i (hi:i<26:=by omega):=h i hi;cases u;cases v;simp only[Vec26.mk.injEq]
 exact⟨g 0,g 1,g 2,g 3,g 4,g 5,g 6,g 7,g 8,g 9,g 10,g 11,g 12,g 13,g 14,g 15,g 16,g 17,g 18,g 19,g 20,g 21,g 22,g 23,g 24,g 25⟩
abbrev Xe:=@Vec26.ext_get
abbrev Pp:=@Xe
abbrev RB:=FX
lemma EU i b e:sv i b e Vec26.zero=Vec26.zero:=Pp _ _ λ s A=>by
 simp only[sv,CL,Vec26.zero,Js _ A];split_ifs;rfl;rw[Nr];intro a x c B;rw[Pn,SM _ (M9 s A).2.1 _ a x c B];split_ifs<;>[(rw[RB];exact sz λ p=>by split_ifs<;>[rw[Js _ p.isLt,Pn];rfl]);rfl]
lemma HR i b e u v:sv i b e (Vec26.add u v)=Vec26.add (sv i b e u) (sv i b e v):=Pp _ _ λ s A=>by
 simp only[Vec26.add,sv,CL,Js _ A];split_ifs;exact (Tet.zero_add TZ).symm;rw[Nr];intro a x c B;simp only[NA,SM _ (M9 s A).2.1 _ a x c B];split_ifs<;>[(simp only[RB,<-V6];exact sc λ p=>by split_ifs<;>[rw[Js _ p.isLt,NA];rfl]);rfl]
lemma Hx R nR:cR Vec26.zero R nR=TZ:=by rw[Nr];intro a b c _;rw[cR,B3,RB,Pn];exact sz λ s=>by split_ifs<;>[rw[Vec26.zero,Js _ s.isLt,Pn];rfl]
lemma IH u v R nR:cR (Vec26.add u v) R nR=(cR u R nR).add (cR v R nR):=by rw[Nr];intro a b c _;simp only[NA,cR,B3,RB,<-V6];exact sc λ s=>by split_ifs<;>[rw[Vec26.add,Js _ s.isLt,NA];rfl]
structure Tet5 where
 (s0 s1 s2 s3 s4:ℕ)
 deriving DecidableEq
abbrev Xk:=Tet5
abbrev LM:=Xj Xk
def Tet5.zero:Xk:=⟨0,0,0,0,0⟩
def Tet5.add (x y:Xk):Xk:=⟨Nat.add x.s0 y.s0,Nat.add x.s1 y.s1,Nat.add x.s2 y.s2,Nat.add x.s3 y.s3,Nat.add x.s4 y.s4⟩
def Tet5.getDeg (t:Xk):ℕ->ℕ | 0=>t.s0 | 1=>t.s1 | 2=>t.s2 | 3=>t.s3 | _=>t.s4
abbrev JW:=Tet5.zero
def If(c:ℕ) (t:Xk):Xk :=
 let m:=Nat.mul;let f p:=⟨0,m t.s0 p,m t.s1 p,m t.s2 p,m t.s3 p⟩;let g p:=⟨0,0,m t.s0 p,m t.s1 p,m t.s2 p⟩
 match c with | 0=>t | 1=>f (Nat.pow 2 40) | 2=>f (Nat.pow 2 360) | 3=>g (Nat.pow 2 400) | 4=>⟨0,t.s0,t.s1,t.s2,t.s3⟩ | 5=>g (Nat.pow 2 40) | 6=>g (Nat.pow 2 360) | _=>⟨0,0,0,m t.s0 (Nat.pow 2 400),m t.s1 (Nat.pow 2 400)⟩
def Ig(c:ℕ) (t:Xk):Xk :=
 let m:=Nat.mul;let f p:=⟨0,m t.s0 p,m t.s1 p,m t.s2 p,m t.s3 p⟩;let g p:=⟨0,0,m t.s0 p,m t.s1 p,m t.s2 p⟩
 match c with | 0=>t | 1=>f (Nat.pow 2 400) | 2=>f (Nat.pow 2 40) | 3=>g (Nat.pow 2 440) | 4=>f (Nat.pow 2 360) | 5=>g (Nat.pow 2 760) | 6=>g (Nat.pow 2 400) | _=>⟨0,0,0,m t.s0 (Nat.pow 2 800),m t.s1 (Nat.pow 2 800)⟩
lemma Tet5.zero_add t:JW.add t=t:=by cases t;simp[Tet5.zero,Tet5.add]
lemma Qe c:If c JW=JW:=by rcases c with _|_|_|_|_|_|_|_|c<;>simp only[If,Tet5.zero,Vp,XI]
lemma Qf c:Ig c JW=JW:=by rcases c with _|_|_|_|_|_|_|_|c<;>simp only[Ig,Tet5.zero,Vp,XI]
def Hy(b e:Bool):Xj (List ℕ):=
 Hd λ s=>if e&&(BW (c2 s) 2 != b) then [] else Lw.filter λ p=>((u2 p&&&(c2 p ^^^ c2 s))==0)&&(Er 2 (c2 p) (c2 s) b==u2 s)
def JR:Xj (List ℕ):=Hd λ r=>Lw.filter λ s=>((u2 s|||u2 r)&&&(c2 s ^^^ c2 r))==0
def Ih:Xj (List ℕ):=⟨[0,1,3,4,7,8,11,12,13,15,17,23,24,25],[1,2,11,12,15,16,17,18,25],[0,3,7,13,23],[3,4,5,6,7,8,9,10,23,24],[11,12,25],[0,13],[1,15],[],[],[],[],[0,1,2,3,5,7,9,11,12,13,15,16,23,25],[],[13,14,15,17,19,21,23,24,25],[0,1,3,4,11],[15,16,17,18,19,20,21,22],[13,14],[25],[23],[1,2],[0],[11],[3],[0,3,4,5,6,13,14,23,24],[1,11,15,19,25],[0,1,2,3,5,11,13,14,15,16,19,20,23,25]⟩
def Ii:Xj (List ℕ):=let p:=Ih;⟨p.s0,p.s1,p.s2,[3,4,5,6,7,8,9,10],[11,12],[0],[1],[23,24],[25],[13],[15],[0,1,2,3,5,7,9,11,12],[13,15,16,23,25],[0,1,3,4,11,13,14,15,17,19,21,23,24,25],[],1::2::p.s15,[0,13,14],[11,25],[3,23],[],[],[],[],p.s23,p.s24,p.s25⟩
def LN:Xj (List ℕ):=let t:=Ii;⟨[],[],[],[],[],[],[],[],[],[],[],[],[],t.s13,[],t.s15,t.s16,t.s17,t.s18,[],[],[],[],t.s23,t.s24,t.s25⟩
def Ly:Xj (List ℕ):=let p:=Ih;let q:=Ii;let a:=q.s3;let b:=p.s15;let c:=a++[11,12];let d:=13::14::b++[23,25];⟨p.s0,[0,1,2,3,7,11,12,13,15,16,17,18,23,25],p.s1,0::1::c++[13,15,23,24,25],0::a++[13,23,24],c++[23,24,25],p.s3,0::1::c,0::a,c,a,p.s11,q.s11,q.s13,p.s13,0::1::2::3::11::d,1::2::11::b++[25],0::1::2::13::14::b,q.s15,d,b++[25],13::14::b,b,[0,1,3,4,5,6,11,13,14,15,19,23,24,25],p.s23,p.s25⟩
def fb(x k:ℕ):Bool:=(x/(match k with | 0=>1 | 1=>2 | _=>4))%2==1
lemma Lz x k (A:k<3):BW x k=fb x k:=by interval_cases k<;>simp[BW,fb,Nat.shiftRight_eq_div_pow]
def Pq(m a b:ℕ):Bool:=(!fb m 0||fb a 0==fb b 0)&&(!fb m 1||fb a 1==fb b 1)&&(!fb m 2||fb a 2==fb b 2)
lemma R7 m a b (hm:m<8) (C:a<8) (B:b<8):((m&&&(a ^^^ b))==0)=Pq m a b:=by
 refine Bool.eq_iff_iff.mpr ?_;rw[VI,HH m a b hm C B];simp only[Pq,Vb,Vj,W4,VI];refine⟨λ h=>?_,λ⟨⟨h0,h1⟩,h2⟩ r hr=>by rw[Lz _ _ r.isLt]at hr;rw[Lz _ _ r.isLt,Lz _ _ r.isLt];fin_cases r<;>simp_all⟩
 have g (r:Fin 3):fb m r.1=true->fb a r.1=fb b r.1:=by simpa[Lz _ _ r.isLt] using h r
 have A {x y z:Bool} (q:x=true->y=z):x=false\/y=z:=by cases x<;>[exact .inl rfl;exact .inr (q rfl)]
 exact⟨⟨A (g 0),A (g 1)⟩,A (g 2)⟩
lemma T8 u v a b (C:u<8) (D:v<8) (B:a<8) (A:b<8):(((u|||v)&&&(a ^^^ b))==0)=(Pq u a b&&Pq v a b):=by
 have z x:x=0↔∀k,x.testBit k=false:=⟨λ h k=>by simp[h],λ h=>XG λ k=>by simp[h]⟩
 rw[show (((u|||v)&&&(a ^^^ b))==0)=(((u&&&(a ^^^ b))==0)&&((v&&&(a ^^^ b))==0)) from Bool.eq_iff_iff.mpr <| by
  simp only[Vb,VI,z,Wu,Nat.testBit_or,W3,<-forall_and];exact forall_congr' λ k=>by cases u.testBit k<;>cases v.testBit k<;>cases a.testBit k<;>cases b.testBit k<;>decide,
  R7 u a b C B A,R7 v a b D B A]
def Th(p c:ℕ) (b:Bool):ℕ :=
 let C:=fb c 0;let A:=fb c 1;let B:=fb c 2
 (if fb p 0==C||A==C then 0 else 1)+(if fb p 1==A||C==A||B==A then 0 else 2)+(if fb p 2==B||A==B||b==B then 0 else 4)
def Ti(b e:Bool):Xj (List ℕ):=
 Hd λ s=>if e&&(fb (c2 s) 2 != b) then [] else Lw.filter λ p=>Pq (u2 p) (c2 p) (c2 s)&&(Th (c2 p) (c2 s) b==u2 s)
def Tj:Xj (List ℕ):=Hd λ r=>Lw.filter λ s=>Pq (u2 s) (c2 s) (c2 r)&&Pq (u2 r) (c2 s) (c2 r)
lemma R8 b e:Hy b e=Ti b e:=Pp _ _ λ s A=>by
 simp only[Hy,Ti,Js _ A,Lz _ 2 (by omega)];split_ifs;rfl
 exact List.filter_congr λ p B=>by
  have h:=List.mem_range.mp B;rw[R7 _ _ _ (M9 p h).2.2.1 (M9 p h).2.1 (M9 s A).2.1];simp only[Er,Th,Uj,Lz _ 0 (by omega),Lz _ 1 (by omega),Lz _ 2 (by omega),show (2==0)=false from rfl,show (2==1)=false from rfl,show (2==2)=true from rfl,Bool.false_and,Vg,XH]
lemma T9:JR=Tj:=Pp _ _ λ r A=>by
 simp only[JR,Tj,Js _ A];exact List.filter_congr λ s B=>by have h:=List.mem_range.mp B;exact T8 _ _ _ _ (M9 s h).2.2.1 (M9 r A).2.2.1 (M9 s h).2.1 (M9 r A).2.1
lemma Ns:Hy false false=Ih:=(R8 false false).trans rfl
lemma Nt:Hy true false=Ii:=(R8 true false).trans rfl
lemma Nu:Hy true true=LN:=(R8 true true).trans rfl
lemma Pr:JR=Ly:=T9.trans rfl
def NB(B:ℕ->Xk->Xk) (A:Xj (List ℕ)) (v:LM):LM:=Hd λ s=>B (c2 s) ((A.get s).foldl (λ a p=>Tet5.add a (v.get p)) JW)
def K4(A:Xj (List ℕ)) (v:LM):LM:=Hd λ r=>(A.get r).foldl (λ a s=>Tet5.add a (v.get s)) JW
abbrev NC:=NB
def Cb:=NC If Ih
def D1:=NC If Ii
def D8:=NC If LN
def Du:=NC Ig Ih
def HI:=NC Ig Ii
def Fg:=NC Ig LN
def Gu:=K4 Ly
def LO(e:ℕ->ℕ->ℕ->ℕ) (A B:Bool) (s k:ℕ):ℕ :=
 let c:=c2 s;let u:=u2 s;let x:=b9 c 0;let y:=b9 c 1;let z:=b9 c 2
 Lw.foldl (λ a l=>if ((u2 l&&&(c2 l ^^^ c))==0)&&(!B||(BW c 2==A))&&(Er 2 (c2 l) c A==u)&&(x+y+z==k) then Nat.add a (Nat.pow 2 (Nat.add (Nat.mul 40 (e k x y)) (Nat.mul 1640 l))) else a) 0
def Mr(e:ℕ->ℕ->ℕ->ℕ) (B A:Bool):LM:=Hd λ s=>⟨LO e B A s 0,LO e B A s 1,LO e B A s 2,LO e B A s 3,LO e B A s 4⟩
def LP:=Mr (λ _ x y=>Nat.add x (Nat.mul 9 y))
def LQ:=Mr (λ k x y=>Nat.add (Nat.add x y) (Nat.mul 9 (Nat.sub k y)))
def Ps:=LP false false
def Pt:=LP true false
def Pu:=LP true true
def Pv:=LQ false false
def Pw:=LQ true false
def Px:=LQ true true
def HJ(e:ℕ->ℕ->ℕ->ℕ) (t:Tet) (k:ℕ):ℕ :=
 ∑a:F5,∑b:F5,if a.1+b.1<=k then t.get a.1 b.1 (k-a.1-b.1)*2^(40*e k a.1 b.1) else 0
def EC(t:Tet) (k:ℕ):ℕ:=HJ (λ _ a b=>a+9*b) t k
def D9(t:Tet) (k:ℕ):ℕ:=HJ (λ k a b=>(a+b)+9*(k-b)) t k
abbrev cP:=EC
abbrev cQ:=D9
def Gj(A:Tet->ℕ->ℕ) (M:MT):Xk :=
 ⟨∑l:Jr,A (M l) 0*2^(1640*l.1),∑l:Jr,A (M l) 1*2^(1640*l.1),∑l:Jr,A (M l) 2*2^(1640*l.1),∑l:Jr,A (M l) 3*2^(1640*l.1),∑l:Jr,A (M l) 4*2^(1640*l.1)⟩
def F8:=Gj cP
def Hz:=Gj cQ
def BU(F:FV):LM:=Hd λ s=>F8 λ l=>(F l).get s
def CQ(F:FV):LM:=Hd λ s=>Hz λ l=>(F l).get s
abbrev pV:=BU
abbrev qV:=CQ
lemma L0 e k:HJ e TZ k=0:=by simp[HJ,Pn]
lemma PP k:cP TZ k=0:=L0 _ k
lemma PQ k:cQ TZ k=0:=L0 _ k
lemma Py e (x y:Tet) k:HJ e (x.add y) k=HJ e x k+HJ e y k:=by simp only[HJ,<-V6];exact sc λ _=>sc λ _=>by split_ifs<;>[rw[NA,add_mul];simp]
lemma Pz x y k:cP (x.add y) k=cP x k+cP y k:=Py _ x y k
lemma P0 x y k:cQ (x.add y) k=cQ x k+cQ y k:=Py _ x y k
lemma Nv pt (A:∀k,pt TZ k=0):Gj pt (λ _=>TZ)=JW:=by simp[Gj,Tet5.zero,A]
lemma LR:F8 (λ _=>TZ)=JW:=Nv cP PP
lemma Nw:Hz (λ _=>TZ)=JW:=Nv cQ PQ
lemma Om pt (A:∀x y k,pt (x.add y) k=pt x k+pt y k) (x y:MT):Gj pt (λ l=>(x l).add (y l))=Tet5.add (Gj pt x) (Gj pt y):=by simp only[Gj,Tet5.add,A,add_mul,V6];rfl
lemma Kh(B A:MT):F8 (λ l=>(B l).add (A l))=Tet5.add (F8 B) (F8 A):=Om cP Pz B A
lemma L1(B A:MT):Hz (λ l=>(B l).add (A l))=Tet5.add (Hz B) (Hz A):=Om cQ P0 B A
lemma Nx(e d:ℕ->ℕ->ℕ->ℕ) (E:∀k a b x y z,a+b<=k->x<=a->y<=b->z<=k-a-b->e k a b=e (k-(x+y+z)) (a-x) (b-y)+d x y z) nc (D:nc<8) t k (L:k<=4):
 let x:=b9 nc 0;let y:=b9 nc 1;let z:=b9 nc 2;HJ e (t.shift nc) k=if x+y+z<=k then HJ e t (k-(x+y+z))*2^(40*d x y z) else 0:=by
 dsimp only;set x:=b9 nc 0;set y:=b9 nc 1;set z:=b9 nc 2;set s:=x+y+z;let C a b:=a+b<=k/\x<=a/\y<=b/\z<=k-a-b;let f a b:=if C a b then t.get (a-x) (b-y) (k-a-b-z)*2^(40*e k a b) else 0
 have G (a b:F5):(if a.1+b.1<=k then (t.shift nc).get a.1 b.1 (k-a.1-b.1)*2^(40*e k a.1 b.1) else 0)=f a.1 b.1:=by
  dsimp only[f,C];by_cases h:a.1+b.1<=k;· simp only[h,↓reduceIte,VD];rw[SM nc D t a.1 b.1 (k-a.1-b.1) (by omega)];split_ifs<;>first | rfl | simp
  simp[h]
 simp only[HJ];simp_rw[G];split_ifs with hle
 · simp_rw[sum_mul];rw[<-WD,<-WD];have A {a b} (h:f a b≠0):C a b:=by by_contra q;simp[f,q]at h
   refine sum_bij_ne_zero (λ(p:F5×F5) _ _=>(⟨p.1.1-x,by omega⟩,⟨p.2.1-y,by omega⟩)) (λ _ _ _=>V5 _) (λ J _ I K _ H h=>?_) (λ⟨⟨u,hu⟩,⟨v,hv⟩⟩ _ hn=>?_) (λ⟨⟨a,ha⟩,⟨b,hb⟩⟩ _ hn=>?_)
   · have:=A I;have:=A H;have:=congrArg (λ p:F5×F5=>p.1.1) h;have:=congrArg (λ p:F5×F5=>p.2.1) h;dsimp[C]at *;exact Un (Fe (by omega)) (Fe (by omega))
   · have h:u+v<=k-s:=by by_contra q;simp[q]at hn
     refine⟨(⟨u+x,by omega⟩,⟨v+y,by omega⟩),V5 _,λ B=>?_,Un (Fe (by dsimp;omega)) (Fe (by dsimp;omega))⟩
     have q:C (u+x) (v+y):=by dsimp[C];omega
     simp only[f,q,↓reduceIte,Vx]at B;have F:=E k (u+x) (v+y) x y z q.1 q.2.1 q.2.2.1 q.2.2.2;simp only[Vx]at F;rw[show k-(u+x)-(v+y)-z=k-s-u-v by omega,F,Wg,pow_add,<-Wa]at B;simp only[h,↓reduceIte]at hn;exact hn B
   · have q:=A hn;dsimp only[C]at q;have h:a-x+(b-y)<=k-s:=by omega
     simp only[f,C,q,h,VR,↓reduceIte];rw[show k-a-b-z=k-s-(a-x)-(b-y) by omega,E k a b x y z q.1 q.2.1 q.2.2.1 q.2.2.2,Wg,pow_add,Wa]
 · exact Po λ _ _=>by dsimp only[f,C];exact VJ (by omega)
lemma OQ nc (A:nc<8) t k (B:k<=4):cP (t.shift nc) k=if sU nc<=k then cP t (k-sU nc)*2^(40*(b9 nc 0+9*b9 nc 1)) else 0 :=
 Nx _ (λ x y _=>x+9*y) (λ _ _ _ _ _ _ _ _ _ _=>by omega) nc A t k B
lemma OR nc (A:nc<8) t k (B:k<=4):cQ (t.shift nc) k=if sU nc<=k then cQ t (k-sU nc)*2^(40*((b9 nc 0+b9 nc 1)+9*(b9 nc 0+b9 nc 2))) else 0 :=
 Nx _ (λ x y z=>(x+y)+9*(x+z)) (λ _ _ _ _ _ _ _ _ _ _=>by omega) nc A t k B
lemma RL(f:Jr->ℕ) c : ∑l:Jr,(f l*c)*2^(1640*l.1)=(∑l:Jr,f l*2^(1640*l.1))*c:=by rw[sum_mul];exact sc λ _=>mul_right_comm _ _ _
lemma Sw(c:Fin 8):b9 c.1 0=c.1%2/\b9 c.1 1=c.1/2%2/\b9 c.1 2=c.1/4%2:=by revert c;decide
lemma Qg nc (B:nc<8) (M:MT):F8 (λ l=>(M l).shift nc)=If nc (F8 M):=by
 have A:=Sw ⟨nc,B⟩;dsimp only at A;have h k (hk:k<=4:=by omega) l:=OQ nc B (M l) k hk
 simp only[F8,Gj,h 0,h 1,h 2,h 3,h 4,sU,A.1,A.2.1,A.2.2];rcases nc with _|_|_|_|_|_|_|_|nc;all_goals first | omega | simp only[If,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub,Nat.reduceLeDiff,Vp,W7,VX,WL,pow_zero,VW,↓reduceIte,RL]
lemma Qh nc (B:nc<8) (M:MT):Hz (λ l=>(M l).shift nc)=Ig nc (Hz M):=by
 have A:=Sw ⟨nc,B⟩;dsimp only at A;have h k (hk:k<=4:=by omega) l:=OR nc B (M l) k hk
 simp only[Hz,Gj,h 0,h 1,h 2,h 3,h 4,sU,A.1,A.2.1,A.2.2];rcases nc with _|_|_|_|_|_|_|_|nc;all_goals first | omega | simp only[Ig,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub,Nat.reduceLeDiff,Vp,W7,VX,WL,pow_zero,VW,↓reduceIte,RL]
lemma Hh(P:ℕ->Bool) (f:ℕ->Tet):Lw.foldl (λ a p=>if P p then a.add (f p) else a) TZ=(Lw.filter P).foldl (λ a p=>a.add (f p)) TZ:=by
 have h (L:List ℕ) (i:Tet):L.foldl (λ a p=>if P p then a.add (f p) else a) i=(L.filter P).foldl (λ a p=>a.add (f p)) i:=by induction L generalizing i with | nil=>rfl | cons x xs ih=>simp only[Ux,W1];cases P x<;>simp[ih]
 exact h _ _
lemma Hf b e v s (A:s<26): (sv 2 b e v).get s=if e&&(BW (c2 s) 2 != b) then TZ else ((Lw.filter λ p=>((u2 p&&&(c2 p ^^^ c2 s))==0)&&(Er 2 (c2 p) (c2 s) b==u2 s)).foldl (λ a p=>a.add (v.get p)) TZ).shift (c2 s):=by rw[sv,CL,Js _ A,Uj];split_ifs<;>[rfl;rw[Hh]]
lemma Jx v R nR:cR v R nR=(Lw.filter λ s=>((u2 s|||nR)&&&(c2 s ^^^ R))==0).foldl (λ a s=>a.add (v.get s)) TZ:=by rw[cR,B3,Hh]
lemma P1(A:MT->Xk) (C:A (λ _=>TZ)=JW) (D:∀x y,A (λ l=>(x l).add (y l))=Tet5.add (A x) (A y)) (F:FV) (L:List ℕ) (E:(L.all λ p=>decide (p<26))=true): L.foldl (λ a p=>Tet5.add a ((Hd λ s=>A λ l=>(F l).get s).get p)) JW=A λ l=>L.foldl (λ a p=>a.add ((F l).get p)) TZ:=by
 have G (L':List ℕ):(L'.all λ p=>decide (p<26))=true->∀(u:Xk) (v:MT),u=A v ->
  L'.foldl (λ a p=>Tet5.add a ((Hd λ s=>A λ l=>(F l).get s).get p)) u=A λ l=>L'.foldl (λ a p=>a.add ((F l).get p)) (v l):=by
  induction L' with | nil=>exact λ _ _ _ h=>h | cons x xs ih=>intro h u v B;simp only[List.all_cons,Vb,decide_eq_true_eq]at h;simp only[Ux,Js _ h.1];exact ih h.2 _ (λ l=>(v l).add ((F l).get x)) (by rw[B,<-D])
 exact G L E JW (λ _=>TZ) C.symm
lemma RM(C:ℕ->Xk->Xk) (A:MT->Xk) (E:A (λ _=>TZ)=JW) (H:∀x y,A (λ l=>(x l).add (y l))=Tet5.add (A x) (A y)) (G:∀c,C c JW=JW) (D:∀c,c<8->∀M,A (λ l=>(M l).shift c)=C c (A M)) b e (F:FV): NC C (Hy b e) (Hd λ s=>A λ l=>(F l).get s)=Hd λ s=>A λ l=>(sv 2 b e (F l)).get s:=Pp _ _ λ s B=>by
 simp only[NC,NB,Hy,Js _ B];split_ifs with hb
 · simp only[List.foldl_nil,G];rw[<-E];congr 1;funext l;rw[Hf _ _ _ s B,VK hb]
 · rw[P1 A E H F _ (by simp[W8];exact λ _ I=>.inr I),<-D _ (M9 s B).2.1]
   congr 1;funext l;rw[Hf _ _ _ s B,VJ hb]
lemma Hi b e F:NC If (Hy b e) (pV F)=pV (Ok b e F):=RM If F8 LR Kh Qe Qg b e F
lemma Hj b e F:NC Ig (Hy b e) (qV F)=qV (Ok b e F):=RM Ig Hz Nw L1 Qf Qh b e F
lemma Ny F:Cb (pV F)=pV (Ok false false F):=by rw[Cb,<-Ns,Hi]
lemma Nz F:D1 (pV F)=pV (Ok true false F):=by rw[D1,<-Nt,Hi]
lemma N1 F:D8 (pV F)=pV (Ok true true F):=by rw[D8,<-Nu,Hi]
lemma N2 F:Du (qV F)=qV (Ok false false F):=by rw[Du,<-Ns,Hj]
lemma N3 F:HI (qV F)=qV (Ok true false F):=by rw[HI,<-Nt,Hj]
lemma N4 F:Fg (qV F)=qV (Ok true true F):=by rw[Fg,<-Nu,Hj]
lemma SN(A:MT->Xk) (C:A (λ _=>TZ)=JW) (D:∀x y,A (λ l=>(x l).add (y l))=Tet5.add (A x) (A y)) (F:FV): Gu (Hd λ s=>A λ l=>(F l).get s)=Hd λ r=>A λ l=>cR (F l) (c2 r) (u2 r):=by
 rw[Gu,<-Pr];refine Pp _ _ λ r B=>?_;simp only[K4,JR,Js _ B];rw[P1 A C D F _ (by simp[W8];exact λ _ E=>.inr E)]
 congr 1;funext l;rw[Jx]
lemma L2 F:Gu (pV F)=Hd (λ r=>F8 (λ l=>cR (F l) (c2 r) (u2 r))):=SN F8 LR Kh F
lemma L3 F:Gu (qV F)=Hd (λ r=>Hz (λ l=>cR (F l) (c2 r) (u2 r))):=SN Hz Nw L1 F
lemma RN e a b c k (B:a<=1) (D:b<=1) (C:c<=1) (E:k<=4):HJ e (Tet.unit a b c) k=if a+b+c=k then 2^(40*e k a b) else 0:=by
 have A x y (q:¬(a=x/\b=y/\c=k-x-y)) (h:x+y<=k):(Tet.unit a b c).get x y (k-x-y)*2^(40*e k x y)=0:=by rw[Tet.get_unit _ _ _ _ _ _ (by omega)];exact mul_eq_zero.mpr (.inl (VJ q))
 simp only[HJ];split_ifs with q
 · rw[s5 ⟨a,by omega⟩ λ x h=>sz λ y=>by split_ifs with g;exact A _ _ (λ p=>h (Fe p.1.symm)) g;rfl,
    s5 ⟨b,by omega⟩ λ y h=>by split_ifs with g;exact A _ _ (λ p=>h (Fe p.2.1.symm)) g;rfl]
   simp only[show a+b<=k by omega,↓reduceIte,show k-a-b=c by omega,Tet.get_unit a b c a b c (by omega),VR,one_mul]
 · exact Po λ _ _=>by split_ifs with g;exact A _ _ (by omega) g;rfl
lemma RO e (q:Bool) c k (B:k<=4):HJ e (if q then tU c else TZ) k=if q/\sU c=k then 2^(40*e k (b9 c 0) (b9 c 1)) else 0:=by
 have A (b:Bool):b.toNat<=1:=by cases b<;>decide
 cases q;simp[L0];simp[RN e _ _ _ _ (A _) (A _) (A _) B]
lemma PR(P:ℕ->Bool) (f:ℕ->ℕ):Lw.foldl (λ a l=>if P l then Nat.add a (f l) else a) 0 = ∑l:Jr,if P l.1 then f l.1 else 0:=by
 have A (L:List ℕ) (i:ℕ):L.foldl (λ a l=>if P l then Nat.add a (f l) else a) i=i+(L.map λ l=>if P l then f l else 0).sum:=by
  induction L generalizing i with
  | nil=>simp
  | cons x xs ih=>
   simp only[Ux,Uq,Uw];cases P x
   · simp only[Va,↓reduceIte,Vv];exact ih i
   · simp only[↓reduceIte];rw[ih,Vo,W2]
 rw[A,Vv,Fin.sum_univ_def,show Lw=(List.finRange 26).map Fin.val by decide,Up];rfl
lemma N5(e A:ℕ->ℕ->ℕ->ℕ) (C:∀k x y,e k x y=A k x y) b en:Mr e b en=Hd λ s=>Gj (HJ A) λ l=>(Lx l b en).get s:=Pp _ _ λ s B=>by
 simp only[Mr,Js _ B,Gj,Tet5.mk.injEq]
 have h k (hk:k<=4:=by omega):LO e b en s k = ∑l:Jr,HJ A ((Lx l b en).get s) k*2^(1640*l.1):=by unfold LO;rw[PR];refine sc λ l=>?_;rw[Lx,FW,Js _ B,Uj,RO A _ _ k hk];simp only[C,W7,Vo,Vp,pow_add,Vb,VI];split_ifs<;>simp_all
 exact⟨h 0,h 1,h 2,h 3,h 4⟩
lemma Hk b e:LP b e=pV (λ l=>Lx l b e):=N5 (λ _ x y=>Nat.add x (Nat.mul 9 y)) (λ _ x y=>x+9*y) (λ _ _ _=>rfl) b e
lemma Hl b e:LQ b e=qV (λ l=>Lx l b e):=N5 (λ k x y=>Nat.add (Nat.add x y) (Nat.mul 9 (Nat.sub k y))) (λ k x y=>(x+y)+9*(k-y)) (λ _ _ _=>rfl) b e
lemma Qi:Ps=pV (λ l=>Lx l false false):=Hk false false
lemma Qj:Pt=pV (λ l=>Lx l true false):=Hk true false
lemma Qk:Pu=pV (λ l=>Lx l true true):=Hk true true
lemma Ql:Pv=qV (λ l=>Lx l false false):=Hl false false
lemma Qm:Pw=qV (λ l=>Lx l true false):=Hl true false
lemma Qn:Px=qV (λ l=>Lx l true true):=Hl true true
lemma HK{B N:ℕ} (C:0<B) (f:Fin N->ℕ) (A:∀i,f i<B): ∑i:Fin N,f i*B^i.1 < B^N:=by
 induction N with | zero=>simp | succ n ih=>
  rw[Fin.sum_univ_castSucc,pow_succ];simp only[Fin.val_castSucc,Fin.val_last]
  have:=ih (λ i=>f i.castSucc) (λ i=>A i.castSucc);have:=A (Fin.last n)
  have:f (Fin.last n)*B^n<=(B-1)*B^n:=Nat.mul_le_mul_right _ (by omega)
  have:B^n+(B-1)*B^n=B^n*B:=by rw[WZ (B^n) B];cases B with | zero=>omega | succ b=>simp[Nat.succ_mul,add_comm]
  omega
lemma II{B N:ℕ} (F:0<B) (f:Fin N->ℕ) (G:∀i,f i<B) (A:Fin N):((∑i:Fin N,f i*B^i.1)/B^A.1)%B=f A:=by
 rcases A with⟨A,C⟩;let L:=univ.filter λ i:Fin N=>i.1 < A;let H:=univ.filter λ i:Fin N=>A < i.1;let D:=∑i∈L,f i*B^i.1;let E:=∑i∈H,f i*B^(i.1-(A+1))
 have J : ∑i:Fin N,f i*B^i.1=D+(f ⟨A,C⟩+E*B)*B^A:=by
  have M:(univ:Finset (Fin N))=insert ⟨A,C⟩ (L ∪ H):=by ext i;simp only[L,H,V5,V7,WP,RK,Ue,true_iff];omega
  conv_lhs=>rw[M,WA (by simp[L,H]),sum_union (disjoint_left.mpr λ i O P=>by simp[L,H]at O P;omega)]
  have K : ∑i∈H,f i*B^i.1=E*B*B^A:=by simp only[E,sum_mul,Wa];refine V3 rfl λ i q=>?_;simp only[H,RK]at q;rw[<-Wa (B^_),<-pow_succ,<-pow_add,show i.1-(A+1)+1+A=i.1 by omega]
  rw[K];ring
 have I:D < B^A:=by
  rw[show D = ∑j:Fin A,f ⟨j.1,by omega⟩*B^j.1 from WE (λ i q=>⟨i.1,by simp only[L,RK]at q;exact q⟩) (λ _ _=>V5 _) (λ _ _ _ _ h=>Fe (by simpa using congrArg Fin.val h)) (λ j _=>⟨⟨j.1,by omega⟩,by simp[L],rfl⟩) (λ _ _=>rfl)]
  exact HK F _ λ _=>G _
 rw[J,Nat.add_mul_div_right _ _ (W6 F),Nat.div_eq_of_lt I,Vv,Nat.add_mul_mod_self_right,XJ (G _)]
def JI:ℕ:=Nat.pow 2 1640
def KC:Xj ℕ:=Hd λ l=>Nat.pow 2 (Nat.mul 1640 l)
lemma L4 l (A:l<26):KC.get l=2^(1640*l):=by rw[KC,Js _ A];rfl
def GV(A:LM) (l r d:ℕ):ℕ :=
 let t:=A.get r;Nat.mod (Nat.div (match d with | 0=>t.s0 | 1=>t.s1 | 2=>t.s2 | 3=>t.s3 | _=>t.s4) (KC.get l)) JI
lemma P2(e:ℕ->ℕ->ℕ->ℕ) (P:Fin 41->Prop) [DecidablePred P] (A fb:Fin 41->ℕ) t k (D:∀i:Fin 41,P i->A i+fb i<=k/\A i<5/\fb i<5/\e k (A i) (fb i)=i.1) (S:∀a b:F5,a.1+b.1<=k->∃i:Fin 41,P i/\A i=a.1/\fb i=b.1): HJ e t k = ∑i:Fin 41,(if P i then t.get (A i) (fb i) (k-A i-fb i) else 0)*(2^40)^i.1:=by
 simp only[HJ];rw[<-WD];symm;have E {i:Fin 41} (h:(if P i then t.get (A i) (fb i) (k-A i-fb i) else 0)*(2^40)^i.1≠0):P i:=by by_contra hc;simp[hc]at h
 refine sum_bij_ne_zero (λ i _ C=>(⟨A i,(D i (E C)).2.1⟩,⟨fb i,(D i (E C)).2.2.1⟩)) (λ _ _ _=>V5 _) (λ J _ K N _ L h=>?_) (λ⟨a,b⟩ _ C=>?_) (λ i _ C=>?_)
 · have Q:=(D J (E K)).2.2.2;have R:=(D N (E L)).2.2.2
   have:=congrArg (λ p:F5×F5=>p.1.1) h;have:=congrArg (λ p:F5×F5=>p.2.1) h;dsimp at *;exact Fe (by rw[<-Q,<-R,this,‹A J=A N›])
 · have H:a.1+b.1<=k:=by by_contra h;simp[h]at C
   rcases S a b H with⟨i,B,F,G⟩;refine⟨i,V5 _,λ I=>?_,Un (Fe F) (Fe G)⟩;have O:=(D i B).2.2.2;simp only[B,↓reduceIte,F,G,<-pow_mul]at I;rw[<-O,F,G]at I;exact C (by simpa[H] using I)
 · have B:=E C;have M:=D i B;simp only[B,M.1,↓reduceIte,<-pow_mul,M.2.2.2]
lemma RP t k:cP t k = ∑i:Fin 41,(if i.1%9+i.1/9<=k/\i.1%9<5/\i.1/9<5 then t.get (i.1%9) (i.1/9) (k-i.1%9-i.1/9) else 0)*(2^40)^i.1 :=
 P2 _ (λ i=>i.1%9+i.1/9<=k/\i.1%9<5/\i.1/9<5) (λ i=>i.1%9) (λ i=>i.1/9) t k (λ _ h=>⟨h.1,h.2.1,h.2.2,by omega⟩) (λ a b A=>⟨⟨a.1+9*b.1,by omega⟩,by dsimp;omega,by dsimp;omega,by dsimp;omega⟩)
lemma SO(f:Fin 41->ℕ) (h:∀i,f i<2^40): ∑i:Fin 41,f i*(2^40)^i.1<2^1640:=by rw[show (2:ℕ)^1640=(2^40)^41 by rw[<-pow_mul]];exact HK OP f h
lemma H8 t k (A:k<=4) (h:Ol t k):cP t k<2^1640:=by rw[RP];exact SO _ λ i=>by split_ifs<;>[exact h _ _ _ (by omega);exact OP]
lemma Jt t k (B:k<=4) (h:Ol t k):cQ t k<2^1640:=by
 rw[cQ,D9,P2 _ (λ i=>i.1%9<=k/\i.1/9<=k/\k<=i.1%9+i.1/9) (λ i=>i.1%9+i.1/9-k) (λ i=>k-i.1/9) t k (λ _ h=>by omega) (λ a b A=>⟨⟨(a.1+b.1)+9*(k-b.1),by omega⟩,by dsimp;omega,by dsimp;omega,by dsimp;omega⟩)]
 exact SO _ λ i=>by split_ifs<;>[exact h _ _ _ (by omega);exact OP]
lemma UA(t:Xk):t.getDeg 0=t.s0:=rfl
lemma UB(t:Xk):t.getDeg 1=t.s1:=rfl
lemma UC(t:Xk):t.getDeg 2=t.s2:=rfl
lemma UD(t:Xk):t.getDeg 3=t.s3:=rfl
lemma UE(t:Xk):t.getDeg 4=t.s4:=rfl
lemma On(A:Tet->ℕ->ℕ) (M:MT) k (D:k<=4):(Gj A M).getDeg k = ∑j:Jr,A (M j) k*(2^1640)^j.1:=by
 have B:k=0\/k=1\/k=2\/k=3\/k=4:=by omega
 have C:(Gj A M).getDeg k = ∑j:Jr,A (M j) k*2^(1640*j.1):=by rcases B with rfl|rfl|rfl|rfl|rfl;rw[UA];rfl;rw[UB];rfl;rw[UC];rfl;rw[UD];rfl;rw[UE];rfl
 rw[C];exact sc λ _=>by rw[pow_mul]
lemma Sx a b:Nat.div a b=a/b:=rfl
lemma Sy a b:Nat.mod a b=a%b:=rfl
lemma P3(A:Tet->ℕ->ℕ) (D:∀t k,k<=4->Ol t k->A t k<2^1640) F l r d (B:l<26) (H:r<26) (C:d<=4) (E:Su F r d): GV (Hd λ s=>Gj A λ i=>(F i).get s) l r d=A ((F ⟨l,B⟩).get r) d:=by
 have G:GV (Hd λ s=>Gj A λ i=>(F i).get s) l r d=(((Hd λ s=>Gj A λ i=>(F i).get s).get r).getDeg d/KC.get l)%JI:=by dsimp only[GV];rw[Sx,Sy];apply congrArg (·%JI);apply congrArg (·/KC.get l);rcases d with _|_|_|_|_|d<;>rfl
 rw[G,Js _ H,L4 l B,show JI=2^1640 by rw[JI,W7],pow_mul,On A _ d C]
 exact II (W6 Ws) (λ i=>A ((F i).get r) d) (λ i=>D _ d C (E i)) ⟨l,B⟩
lemma Ij F l r d (A:l<26) (C:r<26) (D:d<=4) (B:Su F r d):GV (pV F) l r d=cP ((F ⟨l,A⟩).get r) d:=P3 cP H8 F l r d A C D B
lemma Ik F l r d (A:l<26) (C:r<26) (D:d<=4) (B:Su F r d):GV (qV F) l r d=cQ ((F ⟨l,A⟩).get r) d:=P3 cQ Jt F l r d A C D B
lemma NW{C A:MT} {k:ℕ} (I:k<=4) (G:∀l,Ol (C l) k) (F:∀l,Ol (A l) k) (H:(F8 C).getDeg k=(F8 A).getDeg k): ∀l:Jr,∀a b c,a+b+c=k->(C l).get a b c=(A l).get a b c:=by
 have K (l:Jr):cP (C l) k=cP (A l) k:=by
  have E (M:MT) (hM:∀l,Ol (M l) k):((F8 M).getDeg k/(2^1640)^l.1)%2^1640=cP (M l) k:=by rw[F8,On _ _ k I];exact II (W6 Ws) (λ j=>cP (M j) k) (λ j=>H8 _ k I (hM j)) l
  rw[<-E C G,H,E A F]
 intro l a b c J;let B:Fin 41:=⟨a+9*b,by omega⟩
 have D (M:MT) (hM:∀l,Ol (M l) k):(cP (M l) k/(2^40)^B.1)%2^40=(M l).get a b c:=by
  rw[RP,II OP _ (λ i=>by split_ifs<;>[exact hM l _ _ _ (by omega);exact OP]) B]
  rw[show B.1%9=a by dsimp[B];omega,show B.1/9=b by dsimp[B];omega,VK (by omega:a+b<=k/\a<5/\b<5),show k-a-b=c by omega]
 rw[<-D C G,K l,D A F]
def Il(k:ℕ):ℕ:=Nat.pow 2 (Nat.mul 40 k)
def Ms(D E:LM) (s F C A O N L M:ℕ):ℕ :=
 let a:=Nat.add;let u:=Nat.sub;let b:=Nat.ble;let H:=a s 9
 if b A H then let B:=u H A;if b B 4 then
  let G:=a B F;let K:=a B C;if b 3 G then if b 3 K then
   let I:=u G 3;let J:=u K 3;if b I 8 then if b J 8 then
    let p:=GV D O N s;if Nat.beq p 0 then 0 else let q:=GV E L M B
    if Nat.beq q 0 then 0 else Nat.mod (Nat.div (Nat.mul p q) (Il (a I (Nat.mul 9 J)))) 1099511627776
   else 0 else 0 else 0 else 0 else 0 else 0
abbrev Mt(C B:Tet) (s A:ℕ) (i:Fin 81) (a b u v:F5):ℕ :=
 if a.1+b.1<=s/\u.1+v.1<=A/\a.1+(u.1+v.1)=i.1%9/\b.1+(A-v.1)=i.1/9
 then C.get a.1 b.1 (s-a.1-b.1)*B.get u.1 v.1 (A-u.1-v.1) else 0
abbrev R9(B A:Tet) (s:ℕ) (x y z:ℤ):ℕ :=
 ∑a:F5,∑b:F5,∑c:F5,
  if a.1+b.1+c.1=s/\0<=(a.1:ℤ)-x/\0<=(b.1:ℤ)-y/\0<=(c.1:ℤ)-z/\((a.1:ℤ)-x)+((b.1:ℤ)-y)+((c.1:ℤ)-z)<=4
  then B.get a.1 b.1 c.1*A.get ((c.1:ℤ)-z).toNat ((b.1:ℤ)-y).toNat ((a.1:ℤ)-x).toNat else 0
def cC(C B:Tet) (s A:ℕ) (i:Fin 81):ℕ:=∑a:F5,∑b:F5,∑u:F5,∑v:F5,Mt C B s A i a b u v
lemma SA:(∑a:F5,∑b:F5,if a.1+b.1<=4 then (1:ℕ) else 0)=15:=by decide
lemma Sg t1 t2 s sp (I:s<=4) (F:sp<=4):cP t1 s*cQ t2 sp = ∑i:Fin 81,cC t1 t2 s sp i*(2^40)^i.1:=by
 simp only[cP,cQ,EC,D9,HJ];simp_rw[sum_mul,mul_sum]
 have D (a b u v:F5):
  (if a.1+b.1<=s then t1.get a.1 b.1 (s-a.1-b.1)*2^(40*(a.1+9*b.1)) else 0)*(if u.1+v.1<=sp then t2.get u.1 v.1 (sp-u.1-v.1)*2^(40*((u.1+v.1)+9*(sp-v.1))) else 0) =
  ∑i:Fin 81,Mt t1 t2 s sp i a b u v*(2^40)^i.1:=by
  rcases a with⟨a,J⟩;rcases b with⟨b,G⟩;rcases u with⟨u,H⟩;rcases v with⟨v,K⟩;dsimp only[Mt];by_cases C:a+b<=s/\u+v<=sp
  · rcases C with⟨B,E⟩;simp only[B,E,↓reduceIte,VD];let A:Fin 81:=⟨(a+(u+v))+9*(b+(sp-v)),by omega⟩
    rw[Wd A (λ i _ h=>by rw[VJ λ q=>h (Fe (by dsimp[A];omega)),VX]) (λ h=>absurd (V5 A) h)]
    simp only[show A.1%9=a+(u+v) by dsimp[A];omega,show A.1/9=b+(sp-v) by dsimp[A];omega,VR,↓reduceIte,<-pow_mul]
    rw[mul_mul_mul_comm,<-pow_add,show 40*(a+9*b)+40*(u+v+9*(sp-v))=40*A.1 by dsimp[A];ring]
  · rcases not_and_or.mp C with B|B<;>simp[B]
 simp_rw[D,WC (s:=(univ:Finset F5)) (t:=(univ:Finset (Fin 81)))];exact sc λ _=>by simp only[cC,sum_mul]
lemma Tb t1 t2 s sp (M:s<=4) (I:sp<=4) (B:SK t1) (C:SK t2) (i:Fin 81):cC t1 t2 s sp i<2^40:=by
 set q:=i.1/9;set m:=i.1%9
 have F (a b:F5): ∑u:F5,∑v:F5,Mt t1 t2 s sp i a b u v<2^36:=by
  rcases a with⟨a,N⟩;rcases b with⟨b,L⟩;dsimp only[Mt];by_cases G:a+b<=s/\b<=q/\q-b<=sp/\a<=m/\sp-(q-b)<=m-a/\m-a<=sp
  · let A:F5:=⟨sp-(q-b),by omega⟩;let E:F5:=⟨(m-a)-A.1,by omega⟩
    have H:A.1=sp-(q-b):=rfl;have J:E.1=m-a-A.1:=rfl;rw[s5 E λ u h=>sz λ v=>VJ λ q=>h (Fe (by omega)),Sv A λ v q=>Fe (by omega)]
    split_ifs<;>[exact (Nat.mul_lt_mul_of_lt_of_lt (B _ _ _ (by omega)) (C _ _ _ (by omega))).trans_eq (by rw[<-pow_add]);exact R6]
  · rw[Po λ u v=>VJ λ K=>G (by omega)];exact R6
 have D:cC t1 t2 s sp i<=15*2^36 :=
  (show cC t1 t2 s sp i <= ∑a:F5,∑b:F5,(if a.1+b.1<=4 then 2^36 else 0) from
    sum_le_sum λ a _=>sum_le_sum λ b _=>by split_ifs<;>[exact le_of_lt (F a b);exact le_of_eq (Po λ _ _=>VJ (by omega))]).trans_eq <| by
   rw[show (∑a:F5,∑b:F5,if a.1+b.1<=4 then 2^36 else 0)=(∑a:F5,∑b:F5,if a.1+b.1<=4 then 1 else 0)*2^36 by simp only[sum_mul];exact sc λ _=>sc λ _=>by split_ifs<;>simp,SA]
 exact lt_of_le_of_lt D (by rw[show (2:ℕ)^40=16*2^36 by rw[show (16:ℕ)=2^4 from rfl,<-pow_add]];exact Nat.mul_lt_mul_of_pos_right (by decide) R6)
lemma Tc t1 t2 (s B C A:ℕ) (R:s<=4) (N:B<=4) (L:C<=8) (P:A<=8) (x y z:ℤ) (M:(B:ℤ)=(s:ℤ)-(x+y+z)) (I:(C:ℤ)=(B:ℤ)+x) (J:(A:ℤ)=(B:ℤ)+y):cC t1 t2 s B ⟨C+9*A,by omega⟩=R9 t1 t2 s x y z:=by
 simp only[cC,Mt,show (C+9*A)%9=C by omega,show (C+9*A)/9=A by omega]
 refine sc λ⟨a,ha⟩=>sc λ⟨b,hb⟩=>?_;dsimp only;by_cases H:a+b<=s
 · let E:F5:=⟨s-a-b,by omega⟩;have O:E.1=s-a-b:=rfl
   conv_rhs=>rw[Sv E λ c q=>Fe (by omega)]
   by_cases D:0<=(a:ℤ)-x/\0<=(b:ℤ)-y/\0<=(E.1:ℤ)-z
   · have:=W9 D.1;have:=W9 D.2.1;have:=W9 D.2.2
     let G:F5:=⟨((E.1:ℤ)-z).toNat,by omega⟩;let F:F5:=⟨((b:ℤ)-y).toNat,by omega⟩
     have Q:G.1=((E.1:ℤ)-z).toNat:=rfl;have K:F.1=((b:ℤ)-y).toNat:=rfl
     rw[s5 G λ u h=>sz λ v=>VJ λ q=>h (Fe (by omega)),Sv F λ v q=>Fe (by omega),
      VK (by omega),VK (by omega),show B-G.1-F.1=((a:ℤ)-x).toNat by omega]
   · rw[VJ (by omega)];exact Po λ u v=>VJ (by omega)
 · exact (Po λ _ _=>by simp[H]).trans (sz λ _=>VJ (by omega)).symm
lemma RC F1 F2 s (L:s<=4) (x y z:ℤ) (m : -3<=x/\x<=3) (j : -3<=y/\y<=3) (k : -3<=z/\z<=3) l1 r1 l2 r2 (I:l1<26) (i:r1<26) (H:l2<26) (g:r2<26) (R:∀l,SK ((F1 l).get r1)) (O:∀l,SK ((F2 l).get r2)): Ms (pV F1) (qV F2) s (x+3).toNat (y+3).toNat (x+y+z+9).toNat l1 r1 l2 r2=R9 ((F1 ⟨l1,I⟩).get r1) ((F2 ⟨l2,H⟩).get r2) s x y z:=by
 have Q:(2:ℕ)^18<2^40:=XK (by decide) (by decide)
 set V:=(x+3).toNat;set d1:=(y+3).toNat;set e:=(x+y+z+9).toNat
 have W (h:∀a b c:F5,¬(a.1+b.1+c.1=s/\0<=(a.1:ℤ)-x/\0<=(b.1:ℤ)-y/\0<=(c.1:ℤ)-z/\((a.1:ℤ)-x)+((b.1:ℤ)-y)+((c.1:ℤ)-z)<=4)):
  R9 ((F1 ⟨l1,I⟩).get r1) ((F2 ⟨l2,H⟩).get r2) s x y z=0:=Po λ a b=>sz λ c=>VJ (h a b c)
 have E {u v:ℕ} (h:u<=v):=Nat.ble_eq.mpr h;have J {u v:ℕ}:=(@Wp u v).mp;have U {u v:ℕ} (h:¬u<=v):Nat.ble u v=false:=Bool.eq_false_iff.mpr λ f=>h (J f);unfold Ms;simp only[Vo,Vn,Vp,Sx,Sy];by_cases T:e<=s+9
 · simp only[E T,↓reduceIte];set A:=s+9-e;have Z:(A:ℤ)=(s:ℤ)-(x+y+z):=by omega
   by_cases B:A<=4
   · simp only[E B,↓reduceIte];by_cases G:3<=A+V/\3<=A+d1/\A+V-3<=8/\A+d1-3<=8
     · rcases G with⟨d,Y,S,P⟩;simp only[E d,E Y,E S,E P,↓reduceIte]
       rw[Ij F1 l1 r1 s I i L (λ l a b c h=>lt_trans (R l a b c (by omega)) Q),
         Ik F2 l2 r2 A H g B (λ l a b c h=>lt_trans (O l a b c (by omega)) Q)]
       set D:=(F1 ⟨l1,I⟩).get r1;set C:=(F2 ⟨l2,H⟩).get r2;set K:=A+V-3;set M:=A+d1-3;let N:Fin 81:=⟨K+9*M,by omega⟩
       have F:=II OP (cC D C s A) (Tb D C s A L B (R ⟨l1,I⟩) (O ⟨l2,H⟩)) N;rw[<-Sg D C s A L B]at F
       rw[show (if Nat.beq (cP D s) 0 then 0 else if Nat.beq (cQ C A) 0 then 0 else (cP D s*cQ C A)/Il (K+9*M)%1099511627776)=cC D C s A N by
        split_ifs with hp0 hq0;rw[Nat.beq_eq.mp hp0]at F;simpa using F;rw[Nat.beq_eq.mp hq0]at F;simpa using F
        rw[show Il (K+9*M)=(2^40)^N.1 by simp only[Il,N,W7,Vp,pow_mul],show (1099511627776:ℕ)=2^40 by decide];exact F]
       exact Tc D C s A K M L B S P x y z Z (by omega) (by omega)
     · rw[W λ _ _ _ X=>G (by omega)]
       split_ifs with h1 h2 h3 h4<;>first | rfl | exact absurd ⟨J h1,J h2,J h3,J h4⟩ G
   · rw[U B];exact (W λ _ _ _ X=>by omega).symm
 · rw[U T];exact (W λ _ _ _ X=>by omega).symm
end
section
open Finset
def Δ(f:ℕ->ℤ) (m:ℕ):ℤ:=f (m+1)-f m
def DP:ℕ->(ℕ->ℤ)->ℕ->ℤ
 | 0,f,m=>f m
 | d+1,f,m=>DP d (Δ f) m
lemma UN(f g:ℕ->ℤ):Δ (λ m=>f m+g m)=λ m=>Δ f m+Δ g m:=funext λ _=>by simp only[Δ];ring
lemma UO(f g:ℕ->ℤ):Δ (λ m=>f m-g m)=λ m=>Δ f m-Δ g m:=funext λ _=>by simp only[Δ];ring
lemma UP(c:ℤ) (f:ℕ->ℤ):Δ (λ m=>c*f m)=λ m=>c*Δ f m:=funext λ _=>by simp only[Δ];ring
lemma UQ(f:ℕ->ℤ) (k:ℕ):Δ (λ m=>f (m+k))=λ m=>Δ f (m+k):=funext λ m=>by simp only[Δ,show m+1+k=m+k+1 by omega]
lemma K5(d:ℕ) (f g:ℕ->ℤ) (m:ℕ):DP d (λ x=>f x+g x) m=DP d f m+DP d g m:=by induction d generalizing f g m with | zero=>rfl | succ d ih=>simp only[DP,UN];exact ih (Δ f) (Δ g) m
lemma Sh(d:ℕ) (f g:ℕ->ℤ) (m:ℕ):DP d (λ x=>f x-g x) m=DP d f m-DP d g m:=by induction d generalizing f g m with | zero=>rfl | succ d ih=>simp only[DP,UO];exact ih (Δ f) (Δ g) m
lemma GB(d:ℕ) (c:ℤ) (f:ℕ->ℤ) (m:ℕ):DP d (λ x=>c*f x) m=c*DP d f m:=by induction d generalizing f m with | zero=>rfl | succ d ih=>simp only[DP,UP];exact ih (Δ f) m
lemma Tk(d:ℕ) (f:ℕ->ℤ) (k m:ℕ):DP d (λ x=>f (x+k)) m=DP d f (m+k):=by induction d generalizing f m with | zero=>rfl | succ d ih=>simp only[DP,UQ];exact ih (Δ f) m
lemma FN(d m:ℕ):DP d (λ _=>0) m=0:=by induction d generalizing m with | zero=>rfl | succ d ih=>rw[DP,show Δ (λ _=>(0:ℤ))=λ _=>0 from funext λ _=>by simp[Δ]];exact ih m
lemma Gy{ι:Type} (s:Finset ι) (d:ℕ) (F:ι->ℕ->ℤ) (m:ℕ):DP d (λ x=>∑i∈s,F i x) m=∑i∈s,DP d (F i) m:=by
 classical induction s using Finset.induction_on with
 | empty=>simp only[sum_empty];exact FN d m
 | insert a s ha ih=>rw[show (λ x=>∑i∈insert a s,F i x)=λ x=>F a x+∑i∈s,F i x from funext λ _=>WA ha,K5,ih,WA ha]
lemma Fq(d:ℕ) (f:ℕ->ℤ) (m:ℕ):DP (d+1) f m=DP d f (m+1)-DP d f m:=by induction d generalizing f m with | zero=>rfl | succ d ih=>simp only[DP];exact ih (Δ f) m
lemma Dx{d1 d2 m0:ℕ} (A:d1<=d2) {f:ℕ->ℤ} (B:∀m,m0<=m->DP d1 f m=0):∀m,m0<=m->DP d2 f m=0:=by
 obtain⟨k,rfl⟩:=Vy A;clear A
 induction k with | zero=>simpa using B | succ k ih=>intro m hm;rw[show d1+(k+1)=d1+k+1 by omega,Fq,ih (m+1) (by omega),ih m hm,VZ]
lemma P4{m0:ℕ} {f:ℕ->ℤ} (B:∀m,m0<=m->DP 1 f m=0):∀m,m0<=m->f m=f m0:=by intro m hm;obtain⟨k,rfl⟩:=Vy hm;induction k with | zero=>rfl | succ k ih=>have A:=B (m0+k) (by omega);simp only[DP,Δ]at A;rw[show m0+(k+1)=m0+k+1 by omega];linarith [ih (by omega)]
lemma RQ{m0:ℕ}:∀(k:ℕ) {u v:ℕ->ℤ},(∀x,m0<=x->u x=v x)->∀x,m0<=x->DP k u x=DP k v x
 | 0,_,_,h,x,hx=>h x hx
 | k+1,_,_,h,x,hx=>by rw[Fq,Fq,RQ k h (x+1) (by omega),RQ k h x hx]
lemma SQ:∀(s:ℕ) {d1 d2 m0:ℕ},d1+d2=s->∀ {f g:ℕ->ℤ},(∀m,m0<=m->DP (d1+1) f m=0)->(∀m,m0<=m->DP (d2+1) g m=0)->∀m,m0<=m->DP (d1+d2+1) (λ x=>f x*g x) m=0
 | 0,0,0,_,_,_,_,hf,hg,m,hm=>by simp only[DP,Δ,P4 hf m hm,P4 hf (m+1) (by omega),P4 hg m hm,P4 hg (m+1) (by omega),VZ]
 | 0,_+1,_,_,_,_,_,_,_,_,_ | 0,_,_+1,_,_,_,_,_,_,_,_=>by omega
 | s+1,0,d2,_,_,_,_,hf,hg,m,hm=>by rw[RQ (0+d2+1) (λ x A=>by rw[P4 hf x A]) m hm,Vv,GB,hg m hm,VY]
 | s+1,d1+1,0,_,_,_,_,hf,hg,m,hm=>by rw[RQ (d1+1+0+1) (λ x A=>by rw[P4 hg x A,WZ]) m hm,Vw,GB,hf m hm,VY]
 | s+1,d1+1,d2+1,_,_,f,g,hf,hg,m,hm=>by
  rw[show d1+1+(d2+1)+1=d1+(d2+1)+1+1 by omega,DP,show Δ (λ x=>f x*g x)=λ x=>Δ f x*g (x+1)+f x*Δ g x from funext λ _=>by simp only[Δ];ring,K5,
   SQ s (d1:=d1) (d2:=d2+1) (by omega) hf (λ x A=>by rw[Tk];exact hg (x+1) (by omega)) m hm,
   show d1+(d2+1)+1=d1+1+d2+1 by omega,SQ s (d1:=d1+1) (d2:=d2) (by omega) hf hg m hm,VU]
lemma GF:∀(d m0:ℕ) (f g:ℕ->ℤ),(∀m,m0<=m->DP d f m=0)->(∀m,m0<=m->DP d g m=0)->(∀j<d,f (m0+j)=g (m0+j))->∀m,m0<=m->f m=g m
 | 0,_,_,_,hf,hg,_,m,hm=>by have B:=hf m hm;have A:=hg m hm;simp only[DP]at B A;omega
 | d+1,m0,f,g,hf,hg,hi,m,hm=>by
  have D:=GF d m0 (Δ f) (Δ g) hf hg λ j F=>by simp only[Δ];have B:=hi j (by omega);have A:=hi (j+1) (by omega);rw[show m0+(j+1)=m0+j+1 by omega]at A;omega
  have G:=P4 (f:=λ x=>f x-g x) (λ x E=>by simp only[DP,Δ];have:=D x E;simp only[Δ]at this;omega) m hm
  have C:=hi 0 (by omega);simp only[Vw]at C;omega
lemma SB(A D c2 B C:ℤ) (m:ℕ):DP 5 (λ n=>A*(n:ℤ)^4+D*(n:ℤ)^3+c2*(n:ℤ)^2+B*(n:ℤ)+C) m=0:=by simp only[DP,Δ,Vt,Vr];ring
lemma L5(A c2 B C:ℤ) (m:ℕ):DP 4 (λ n=>A*(n:ℤ)^3+c2*(n:ℤ)^2+B*(n:ℤ)+C) m=0:=by simp only[DP,Δ,Vt,Vr];ring
lemma Ki(c2 A B:ℤ) (m:ℕ):DP 3 (λ n=>c2*(n:ℤ)^2+A*(n:ℤ)+B) m=0:=by simp only[DP,Δ,Vt,Vr];ring
lemma RR(A B:ℤ) (m:ℕ):DP 2 (λ n=>A*(n:ℤ)+B) m=0:=by simp only[DP,Δ,Vt,Vr];ring
lemma RT(A:ℤ) (m:ℕ):DP 1 (λ _=>A) m=0:=by simp only[DP,Δ];ring
open Classical in lemma Tl(m k:ℕ):(univ.filter λ S:Fin 3->Fin m->Bool=>Db S 0+Db S 1+Db S 2<=k).card<=∑j∈range (k+1),Wo (3*m) j:=by
 let B (S:Fin 3->Fin m->Bool):Finset (Fin 3×Fin m):=univ.filter λ p=>S p.1 p.2=true
 have D:∀S,(B S).card=Db S 0+Db S 1+Db S 2:=λ S=>by
  rw[WH,show (∑p:Fin 3×Fin m,if S p.1 p.2=true then 1 else 0)=∑p:Fin 3×Fin m,(S p.1 p.2).toNat from V3 rfl λ p _=>by cases S p.1 p.2<;>simp,Vz,Uk];rfl
 refine (card_le_card_of_injOn B (t:=univ.filter λ A:Finset (Fin 3×Fin m)=>A.card<=k) (λ S C=>by simp only[mem_coe,mf]at C ⊢;rw[D];exact C)
  λ F _ E _ h=>funext λ r=>funext λ j=>Bool.eq_iff_iff.mpr<|by simpa[B] using congrArg ((r,j)∈·) h).trans ?_
 rw[show univ.filter (λ A:Finset (Fin 3×Fin m)=>A.card<=k)=(range (k+1)).biUnion λ j=>powersetCard j univ by
  ext A;simp only[mf,WX,mem_range,WV,subset_univ,VD];exact⟨λ h=>⟨A.card,by omega,rfl⟩,fun⟨_,hj,h⟩=>by omega⟩]
 exact card_biUnion_le.trans<|sum_le_sum λ j _=>by rw[card_powersetCard,card_univ,Fintype.card_prod,V1,V1]
lemma KD(B:Fin 3) (L F:Fin 8) (A:List (Bool×Bool)) (D:1<=A.length) (C:ℕ) (E:C<26) (a b c k:ℕ) (H:k<=4) (G:a+b+c<=k): ((C4 B L.1 F.1 A).get C).get a b c<=∑j∈range (k+1),Wo (3*A.length) j:=by
 classical rw[GA B L F A D C E a b c (by omega)]
 exact (Wc λ _ h=>by simp only[mf]at h ⊢;omega).trans (Tl A.length k)
lemma Ke(B:Fin 3) (L D R E:Fin 8) (A:List (Bool×Bool)) (C:1<=A.length) (a b c k:ℕ) (G:k<=4) (F:a+b+c<=k): (B3 (C4 B L.1 D.1 A) R.1 E.1).get a b c<=∑j∈range (k+1),Wo (3*A.length) j:=by
 classical rw[FJ B L D R E A C a b c (by omega)]
 exact (Wc λ _ h=>by simp only[mf]at h ⊢;omega).trans (Tl A.length k)
lemma N6:∑j∈range 5,Wo 27 j=20854:=by simp only[sum_range_succ,sum_range_zero,Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
def Gk(C B:Bool) (u:ℕ->ℕ->ℕ->ℕ->ℤ) (A a b c:ℕ):ℤ :=
 if B&&(BW (Bx A) 2 != C) then 0
 else if(BW (Bx A) 0).toNat<=a/\(BW (Bx A) 1).toNat<=b/\(BW (Bx A) 2).toNat<=c then
  ∑pid:Fin 26,if(Bw pid.1&&&(Bx pid.1^^^Bx A))==0&&Er 2 (Bx pid.1) (Bx A) C==Bw A then
   u pid.1 (a-(BW (Bx A) 0).toNat) (b-(BW (Bx A) 1).toNat) (c-(BW (Bx A) 2).toNat) else 0
 else 0
lemma Im(E B:Bool) (v:Xj Tet) (A:ℕ) (C:A<26) (a b c:ℕ) (D:a+b+c<=4): (((CL 2 E B v).get A).get a b c:ℤ)=Gk E B (λ s x y z=>((v.get s).get x y z:ℤ)) A a b c:=by
 rw[CL,Xc _ C,Gk];dsimp only[Fin.val_two];by_cases G:(B&&(BW (Bx A) 2 != E))=true
 · simp only[G,↓reduceIte,Xh,Vq]
 · simp only[G,Va,↓reduceIte];rw[Tet.get_shift _ (E0 A C).2.1 _ a b c D];by_cases F:(BW (Bx A) 0).toNat<=a/\(BW (Bx A) 1).toNat<=b/\(BW (Bx A) 2).toNat<=c
   · simp only[F,VR,↓reduceIte,FX,Vs];exact V3 rfl λ _ _=>by split_ifs<;>simp
   · simp only[F,↓reduceIte,Vq]
lemma UR(C A:Bool) (u v:ℕ->ℕ->ℕ->ℕ->ℤ) (B a b c:ℕ): Gk C A (λ s x y z=>u s x y z-v s x y z) B a b c=Gk C A u B a b c-Gk C A v B a b c:=by
 simp only[Gk];split_ifs
 · ring
 · rw[<-WT];exact V3 rfl λ _ _=>by split_ifs<;>ring
 · ring
lemma Lf(C A:Bool) (u:ℕ->ℕ->ℕ->ℕ->ℤ) (k:ℕ) (E:∀s<26,∀x y z,x+y+z<=k->u s x y z=0) (B a b c:ℕ) (D:a+b+c<=k): Gk C A u B a b c=0:=by
 simp only[Gk];split_ifs;· rfl
 · exact WK λ p _=>by split_ifs;exact E p.1 p.isLt _ _ _ (by omega);rfl
 · rfl
lemma L6(d:ℕ) (C A:Bool) (F:ℕ->ℕ->ℕ->ℕ->ℕ->ℤ) (B a b c m:ℕ): DP d (λ n=>Gk C A (F n) B a b c) m=Gk C A (λ s x y z=>DP d (λ n=>F n s x y z) m) B a b c:=by
 induction d generalizing F m with
 | zero=>rfl
 | succ d ih=>rw[DP,show Δ (λ n=>Gk C A (F n) B a b c)=λ n=>Gk C A (λ s x y z=>Δ (λ t=>F t s x y z) n) B a b c from funext λ _=>by simp only[Δ,UR]];exact ih _ m
lemma K6{d m0 k:ℕ} (F H:ℕ->ℕ->ℕ->ℕ->ℕ->ℤ) (C:∀m,m0<=m->∀sid<26,∀a b c,a+b+c<=k->F (m+1) sid a b c=Gk false false (F m) sid a b c+H m sid a b c) (E:∀m,m0<=m->∀sid<26,∀a b c,a+b+c<=k->DP d (λ n=>H n sid a b c) m=0) (B:∀sid<26,∀a b c,a+b+c<=k->DP d (λ n=>F n sid a b c) m0=0): ∀m,m0<=m->∀sid<26,∀a b c,a+b+c<=k->DP d (λ n=>F n sid a b c) m=0:=by
 intro m hm;obtain⟨t,rfl⟩:=Vy hm;induction t with
 | zero=>simpa using B
 | succ t ih =>
  intro s D a b c A
  rw[show m0+(t+1)=m0+t+1 by omega,<-Tk d (λ n=>F n s a b c) 1 (m0+t),
   RQ d (λ n G=>C n G s D a b c A) (m0+t) (by omega),K5,L6,E (m0+t) (by omega) s D a b c A,VU]
  exact Lf false false _ k (ih (by omega)) s a b c A
def Fy(t m:ℕ):Bool:=match t with | 0=>Id m | 1=>Fo m | 2=>Fp m | _=>Hw m
def Dl(t m:ℕ):ℕ:=if t==0||t==2 then EK m+2*EI m+4*EN m else EJ m+2*EH m+4*EL m
def Dv(t m:ℕ):ℕ:=if t==0||t==1 then EL m+2*EM m+4*EN m else EJ m+2*EF m+4*EK m
def Dm(t m:ℕ):ℕ :=
 let E:=EJ m;let G:=EF m;let D:=EK m;let B:=EH m;let a4:=EY m;let A:=EI m;let F:=EL m;let H:=EM m;let C:=EN m
 match t with
 | 0=>(if Nat.beq D G||Nat.beq D A then 0 else 1)+(if Nat.beq A D||Nat.beq A a4||Nat.beq A C then 0 else 2)
 | 1=>(if Nat.beq E G||Nat.beq E B then 0 else 1)+(if Nat.beq B E||Nat.beq B a4||Nat.beq B F then 0 else 2)
 | 2=>(if Nat.beq A D||Nat.beq A a4||Nat.beq A C then 0 else 2)+(if Nat.beq C A||Nat.beq C H then 0 else 4)
 | _=>(if Nat.beq B E||Nat.beq B a4||Nat.beq B F then 0 else 2)+(if Nat.beq F B||Nat.beq F H then 0 else 4)
def D2(t m:ℕ):ℕ :=
 let E:=EJ m;let A:=EF m;let D:=EK m;let H:=EH m;let a4:=EY m;let G:=EI m;let F:=EL m;let B:=EM m;let C:=EN m
 match t with
 | 0=>(if Nat.beq F H||Nat.beq F B then 0 else 1)+(if Nat.beq B F||Nat.beq B a4||Nat.beq B C then 0 else 2)
 | 1=>(if Nat.beq B F||Nat.beq B a4||Nat.beq B C then 0 else 2)+(if Nat.beq C G||Nat.beq C B then 0 else 4)
 | 2=>(if Nat.beq E A||Nat.beq E H then 0 else 1)+(if Nat.beq A E||Nat.beq A D||Nat.beq A a4 then 0 else 2)
 | _=>(if Nat.beq A E||Nat.beq A D||Nat.beq A a4 then 0 else 2)+(if Nat.beq D A||Nat.beq D G then 0 else 4)
def Es(t m:ℕ):Bool :=
 let F:=EJ m;let A:=EF m;let D:=EK m;let H:=EH m;let E:=EI m;let G:=EL m;let B:=EM m;let C:=EN m
 match t with | 0=>!(Nat.beq C E||Nat.beq C B) | 1=>!(Nat.beq G H||Nat.beq G B) | 2=>!(Nat.beq D A||Nat.beq D E) | _=>!(Nat.beq F A||Nat.beq F H)
abbrev tH(t:ℕ):ℕ:=if t==0||t==1 then 4 else 1
abbrev tV(t:ℕ):ℕ:=if t==0||t==2 then 4 else 1
lemma Jl(t:Fin 4) (m:Fin 512): (Dm t.1 m.1&&&D7 (Dl t.1 m.1))=Dm t.1 m.1/\(Es t.1 m.1=true->((Dm t.1 m.1|||tH t.1)&&&D7 (Dl t.1 m.1))=(Dm t.1 m.1|||tH t.1)) /\ (D2 t.1 m.1&&&D7 (Dv t.1 m.1))=D2 t.1 m.1/\(Es t.1 m.1=true->((D2 t.1 m.1|||tV t.1)&&&D7 (Dv t.1 m.1))=(D2 t.1 m.1|||tV t.1)):=by
 have F:∀H D I A J C:Bool,let e:=D.toNat+2*A.toNat+4*C.toNat;let u:=(if Nat.beq D.toNat H.toNat||Nat.beq D.toNat A.toNat then 0 else 1)+(if Nat.beq A.toNat D.toNat||Nat.beq A.toNat I.toNat||Nat.beq A.toNat C.toNat then 0 else 2);(u&&&D7 e)=u/\(Bool.not (Nat.beq C.toNat A.toNat||Nat.beq C.toNat J.toNat)=true->((u|||4)&&&D7 e)=(u|||4)):=by decide +kernel
 have E:∀H D I A J C:Bool,let e:=D.toNat+2*A.toNat+4*C.toNat;let u:=(if Nat.beq A.toNat D.toNat||Nat.beq A.toNat I.toNat||Nat.beq A.toNat C.toNat then 0 else 2)+(if Nat.beq C.toNat A.toNat||Nat.beq C.toNat J.toNat then 0 else 4);(u&&&D7 e)=u/\(Bool.not (Nat.beq D.toNat H.toNat||Nat.beq D.toNat A.toNat)=true->((u|||1)&&&D7 e)=(u|||1)):=by decide +kernel
 have B:=Dh m.1;set b:=C1 m.1;have G:∀x y z:Bool,((x||y)||z)=((x||z)||y):=by decide
 fin_cases t<;>(dsimp only[Dl,Dm,Dv,D2,Es,tH,tV];simp only[Nat.reduceBEq,Vf,Vh,Vg,Vi,Va,↓reduceIte,B.1,B.2.1,B.2.2.1,B.2.2.2.1,B.2.2.2.2.1,B.2.2.2.2.2.1,B.2.2.2.2.2.2.1,B.2.2.2.2.2.2.2.1,B.2.2.2.2.2.2.2.2])
 · have p:=F (b 0 1) (b 0 2) (b 1 1) (b 1 2) (b 2 1) (b 2 2);have q:=F (b 1 0) (b 2 0) (b 1 1) (b 2 1) (b 1 2) (b 2 2);exact⟨p.1,p.2,q.1,by rw[Vc];exact q.2⟩
 · have p:=F (b 0 1) (b 0 0) (b 1 1) (b 1 0) (b 2 1) (b 2 0);have q:=E (b 1 0) (b 2 0) (b 1 1) (b 2 1) (b 1 2) (b 2 2);refine⟨p.1,p.2,?_,?_⟩<;>(rw[Vc (Nat.beq (b 2 2).toNat (b 1 2).toNat)];first | exact q.1 | exact q.2)
 · have p:=E (b 0 1) (b 0 2) (b 1 1) (b 1 2) (b 2 1) (b 2 2);have q:=F (b 1 0) (b 0 0) (b 1 1) (b 0 1) (b 1 2) (b 0 2);refine⟨p.1,p.2,?_,?_⟩<;>(rw[Vc (Nat.beq (b 0 0).toNat (b 0 1).toNat),G (Nat.beq (b 0 1).toNat (b 0 0).toNat)];first | exact q.1 | exact q.2)
 · have p:=E (b 0 1) (b 0 0) (b 1 1) (b 1 0) (b 2 1) (b 2 0);have q:=E (b 1 0) (b 0 0) (b 1 1) (b 0 1) (b 1 2) (b 0 2);refine⟨p.1,p.2,?_,?_⟩<;>((try rw[Vc (Nat.beq (b 0 0).toNat (b 0 1).toNat)]);(try rw[G (Nat.beq (b 0 1).toNat (b 0 0).toNat)]);first | exact q.1 | exact q.2)
lemma Oo(t m:ℕ):Dl t m<8:=by unfold Dl EJ EK EH EI EL EN;split_ifs<;>omega
lemma Op(t m:ℕ):Dv t m<8:=by unfold Dv EJ EF EK EL EM EN;split_ifs<;>omega
lemma ND(t m:ℕ):Dm t m<8:=by unfold Dm;dsimp only;split<;>split_ifs<;>omega
lemma NE(t m:ℕ):D2 t m<8:=by unfold D2;dsimp only;split<;>split_ifs<;>omega
abbrev fH(t m:ℕ):Fin 8:=⟨Dl t m,Oo t m⟩
abbrev fN(t m:ℕ):Fin 8:=⟨Dm t m,ND t m⟩
abbrev fV(t m:ℕ):Fin 8:=⟨Dv t m,Op t m⟩
abbrev fW(t m:ℕ):Fin 8:=⟨D2 t m,NE t m⟩
abbrev q2(t:Bool) (e n:ℕ):ℕ:=if t then Cr e (n|||4) else Cr e n
abbrev q0(t:Bool) (e n:ℕ):ℕ:=if t then Cr (Da e) (Da (n|||1)) else Cr (Da e) (Da n)
abbrev a4(w x y z a b c d:Bool):Bool:=(!w||a)&&(!x||b)&&(!y||c)&&(!z||d)
abbrev g4(w x y z:Bool):ℤ:=if(w.toNat+x.toNat+y.toNat+z.toNat)%2=0 then 1 else -1
abbrev SR:=Fin 26->Xj Tet
abbrev S3(m:ℕ):=Fin 3->Fin m->Bool
abbrev G6(m:ℕ):=Fin (6+m)->Fin (6+m)->Bool
abbrev B4:=Bool->Bool->Bool->Bool->ℕ
abbrev Sz:=Bool->Bool->Bool->Bool->ℤ
abbrev cS:=Bx
abbrev uS:=Bw
abbrev L7:=B3
abbrev rS{m:ℕ}:=@Db m
abbrev HL{m:ℕ}:=@E7 m
lemma SS(t:Bool) (e n:ℕ):q2 t e n<26:=by cases t<;>exact DZ _ _
lemma ST(t:Bool) (e n:ℕ):q0 t e n<26:=by cases t<;>exact DZ _ _
lemma S0{α β:Type*} [Fintype α] [AddCommMonoid β] {f g:α->α->α->β} (h:∀a b c,f a b c=g a b c):(∑a,∑b,∑c,f a b c)=∑a,∑b,∑c,g a b c :=
 V3 rfl λ a _=>V3 rfl λ b _=>V3 rfl λ c _=>h a b c
lemma SU{α β:Type*} [Fintype α] [AddCommMonoid β] {f g:α->α->α->α->β} (h:∀a b c d,f a b c d=g a b c d):(∑a,∑b,∑c,∑d,f a b c d)=∑a,∑b,∑c,∑d,g a b c d :=
 V3 rfl λ a _=>S0 (h a)
abbrev F6(m:ℕ):=Fin (6+m)
abbrev vU(c u:Fin 8):=(u.1&&&D7 c.1)=u.1
abbrev SV(c u:Fin 8):=((u.1|||4)&&&D7 c.1)=(u.1|||4)
abbrev SW(c u:Fin 8):=((u.1|||1)&&&D7 c.1)=(u.1|||1)
lemma HZ{α β:Type*} [AddCommMonoid β] {s:Finset α} {f g:α->β} (h:∀x∈s,f x=g x):∑x∈s,f x=∑x∈s,g x:=V3 rfl h
open Classical in lemma UF{X Y:Type} [Fintype X] [Fintype Y] (a b c d:Bool) (A:Fin 4->X->Prop) (B:Fin 4->Y->Prop) (P:X->Prop) (Q:Y->Prop):
  ((univ.filter λ p:X×Y=>P p.1/\Q p.2/\(a=true->A 0 p.1\/B 0 p.2)/\(b=true->A 1 p.1\/B 1 p.2)/\(c=true->A 2 p.1\/B 2 p.2)/\(d=true->A 3 p.1\/B 3 p.2)).card:ℤ) =
  ∑w,∑x,∑y,∑z,if a4 w x y z a b c d then g4 w x y z *
    ((univ.filter λ u:X=>P u/\(w=true->¬A 0 u)/\(x=true->¬A 1 u)/\(y=true->¬A 2 u)/\(z=true->¬A 3 u)).card:ℤ) *
    ((univ.filter λ v:Y=>Q v/\(w=true->¬B 0 v)/\(x=true->¬B 1 v)/\(y=true->¬B 2 v)/\(z=true->¬B 3 v)).card:ℤ) else 0:=by
 have C:∀(p r:Prop) [Decidable p] [Decidable r],(if p/\r then (1:ℤ) else 0)=(if p then 1 else 0)*(if r then 1 else 0):=λ p r _ _=>by by_cases S:p<;>by_cases O:r<;>simp[S,O]
 have I:∀(k:Bool) (u v:Prop) [Decidable u] [Decidable v],(if k=true->u\/v then (1:ℤ) else 0)=∑t:Bool,if !t||k then (if t then (-1:ℤ) else 1)*(if t=true->¬u then 1 else 0)*(if t=true->¬v then 1 else 0) else 0:=λ k u v _ _=>by cases k<;>by_cases U:u<;>by_cases Z:v<;>simp[U,Z]
 have e:∀N f1 f2 M:Bool->ℤ,(∑w,N w)*((∑x,f1 x)*((∑y,f2 y)*(∑z,M z)))=∑w,∑x,∑y,∑z,N w*f1 x*f2 y*M z:=λ _ _ _ _=>by simp only[V2];ring
 have V:∀w x y z,g4 w x y z=(if w then (-1:ℤ) else 1)*(if x then -1 else 1)*(if y then -1 else 1)*(if z then -1 else 1):=λ w x y z=>by cases w<;>cases x<;>cases y<;>cases z<;>norm_num
 have T:∀(D E H F:Bool) (z0 z1 z2 z3:ℤ),(if D then z0 else 0)*(if E then z1 else 0)*(if H then z2 else 0)*(if F then z3 else 0)=if D&&E&&H&&F then z0*z1*z2*z3 else 0:=λ D E H F _ _ _ _=>by cases D<;>cases E<;>cases H<;>cases F<;>simp
 have W:∀(u:X) (v:Y),(if P u/\Q v/\(a=true->A 0 u\/B 0 v)/\(b=true->A 1 u\/B 1 v)/\(c=true->A 2 u\/B 2 v)/\(d=true->A 3 u\/B 3 v) then (1:ℤ) else 0) =
    ∑w,∑x,∑y,∑z,if a4 w x y z a b c d then g4 w x y z*(if P u/\(w=true->¬A 0 u)/\(x=true->¬A 1 u)/\(y=true->¬A 2 u)/\(z=true->¬A 3 u) then (1:ℤ) else 0)*(if Q v/\(w=true->¬B 0 v)/\(x=true->¬B 1 v)/\(y=true->¬B 2 v)/\(z=true->¬B 3 v) then (1:ℤ) else 0) else 0:=λ u v=>by
  by_cases L:P u
  · by_cases J:Q v
    · simp only[L,J,VD];rw[C,C,C,I a,I b,I c,I d,e];apply HZ;intro w _;apply HZ;intro x _;apply HZ;intro y _;apply HZ;intro z _;rw[T,V];by_cases h:a4 w x y z a b c d=true
      · simp only[VK h];rw[C,C,C,C,C,C];ring
      · simp only[VJ h]
    · simp only[J,VQ,VP,↓reduceIte,VY,VL,WL]
  · simp only[L,VQ,↓reduceIte,VY,VX,VL,WL]
 have K:∀ {α:Type} [Fintype α] (G:α->Sz),(∑t:α,∑w,∑x,∑y,∑z,G t w x y z)=∑w,∑x,∑y,∑z,∑t:α,G t w x y z:=λ _=>by rw[WC];apply HZ;intro _ _;rw[WC];apply HZ;intro _ _;rw[WC];apply HZ;intro _ _;rw[WC]
 have R:∀(k:Bool) (s:ℤ) (f:X->ℤ) (g:Y->ℤ),(∑u,∑v,if k then s*f u*g v else 0)=if k then s*(∑u,f u)*(∑v,g v) else 0:=λ k _ _ _=>by cases k;simp;simp only[↓reduceIte,Wa,<-mul_sum,<-sum_mul]
 rw[WH,Vs];simp only[Wq,Vr,Vq];rw[Vz,HZ λ u _=>(HZ λ v _=>W u v).trans (K _),K]
 repeat (apply HZ;intro _ _)
 rw[R];simp only[WH,Vs,Wq,Vr,Vq]
def S5{α:Type}:List α->List α->List α
 | [],ys=>ys
 | x :: xs,ys=>x :: S5 xs ys
def Qz{α:Type} (a:Bool) (u:Bool->α):List (Bool×α):=if a then [(true,u false),(false,u true)] else [(true,u false)]
def S6{α:Type} (a b:Bool) (u:Bool->Bool->α):List (Bool×α):=if b then S5 (Qz a (u · false)) ((Qz a (u · true)).map λ p=>(!p.1,p.2)) else Qz a (u · false)
def Cw(m r:ℕ):ℕ:=match r with | 0=>EJ m+EF m+EK m | 1=>EH m+EY m+EI m | _=>EL m+EM m+EN m
def CT(m c:ℕ):ℕ:=match c with | 0=>EJ m+EH m+EL m | 1=>EF m+EY m+EM m | _=>EK m+EI m+EN m
lemma GC(m:ℕ):C6 m=Cw m 0+Cw m 1+Cw m 2:=by simp[C6,Cw];ring
lemma GD(m:ℕ):C6 m=CT m 0+CT m 1+CT m 2:=by simp[C6,CT];ring
def Kj(B C A D:ℕ):ℕ :=
 let r (i:ℕ):ℕ:=max (if BW (Dm 0 B&&&Dl 0 B) i||BW (Dm 1 C&&&Dl 1 C) i then 1 else 0) ((if BW (Dm 2 A&&&Dl 2 A) i||BW (Dm 3 D&&&Dl 3 D) i then 1 else 0)+Cw A i-Cw B i)
 r 0+r 1+r 2
def Kk(A B C D:ℕ):ℕ :=
 let c (i:ℕ):ℕ:=max (if BW (D2 0 A&&&Dv 0 A) i||BW (D2 2 C&&&Dv 2 C) i then 1 else 0) ((if BW (D2 1 B&&&Dv 1 B) i||BW (D2 3 D&&&Dv 3 D) i then 1 else 0)+CT B i-CT A i)
 c 0+c 1+c 2
def Ei(A C B D:ℕ):ℕ:=C6 A+Kj A C B D+Kk A C B D
def D5(F1 F2:Fin 26->Xj Tet) (G E F D:ℕ) (C A B:ℤ) (s:ℕ):ℕ :=
 if hl1:G<26 then if _hr1:E<26 then if hl2:F<26 then if _hr2:D<26 then
  ∑a:Fin 5,∑b:Fin 5,∑c:Fin 5,
   if a.1+b.1+c.1=s/\0<=(a.1:ℤ)-C/\0<=(b.1:ℤ)-A/\0<=(c.1:ℤ)-B/\((a.1:ℤ)-C)+((b.1:ℤ)-A)+((c.1:ℤ)-B)<=4 then
    (B3 (F1 ⟨G,hl1⟩) (Bx E) (Bw E)).get a.1 b.1 c.1*(B3 (F2 ⟨F,hl2⟩) (Bx D) (Bw D)).get ((c.1:ℤ)-B).toNat ((b.1:ℤ)-A).toNat ((a.1:ℤ)-C).toNat
   else 0
 else 0 else 0 else 0 else 0
def FB(f:Bool->Bool->Bool->Bool->ℕ) (D C B A:Bool):ℤ :=
 ∑t0:Bool,∑t1:Bool,∑t2:Bool,∑t3:Bool,
  if(!t0||D)&&(!t1||C)&&(!t2||B)&&(!t3||A) then (if(t0.toNat+t1.toNat+t2.toNat+t3.toNat)%2=0 then (1:ℤ) else -1)*f t0 t1 t2 t3 else 0
lemma NX(f1 f2:Bool->Bool->Bool->Bool->ℕ) (C D B A:Bool): FB (λ E G F H=>f1 E G F H+f2 E G F H) C D B A=FB f1 C D B A+FB f2 C D B A:=by
 simp only[FB,Vt,Wg,<-V6];repeat (apply HZ;intro _ _)
 split_ifs<;>ring
def DB(F1 F2 J H:Fin 26->Xj Tet) (sMC A B C D:ℕ):ℤ :=
 let E:=4-C6 A-sMC;let I:=Es 0 A;let F:=Es 1 B;let c2:=Es 2 C;let G:=Es 3 D
 ∑s∈range (E+1),
  let fH t0 t1 t2 t3:=D5 F1 F2 (q2 t0 (Dl 0 A) (Dm 0 A)) (q2 t1 (Dl 1 B) (Dm 1 B)) (q0 t2 (Dl 2 C) (Dm 2 C)) (q0 t3 (Dl 3 D) (Dm 3 D)) ((Cw C 0:ℤ)-Cw A 0) ((Cw C 1:ℤ)-Cw A 1) ((Cw C 2:ℤ)-Cw A 2) s;let fV t0 t1 t2 t3:=D5 J H (q2 t0 (Dv 0 A) (D2 0 A)) (q2 t2 (Dv 2 C) (D2 2 C)) (q0 t1 (Dv 1 B) (D2 1 B)) (q0 t3 (Dv 3 D) (D2 3 D)) ((CT B 0:ℤ)-CT A 0) ((CT B 1:ℤ)-CT A 1) ((CT B 2:ℤ)-CT A 2) (E-s)
  ∑b0:Bool,∑b1:Bool,∑b2:Bool,∑b3:Bool,if a4 b0 b1 b2 b3 I F c2 G then g4 b0 b1 b2 b3*FB fH b0 b1 b2 b3*FB fV b0 b1 b2 b3 else 0
lemma KE(D E F2:Fin 26->Xj Tet) (I H F G:ℕ) (C A B:ℤ) (s:ℕ): D5 (λ l=>Vec26.add (D l) (E l)) F2 I H F G C A B s=D5 D F2 I H F G C A B s+D5 E F2 I H F G C A B s:=by
 simp only[D5];split_ifs
 · simp only[IH,Xg,add_mul,<-V6];exact S0 λ _ _ _=>by split_ifs<;>ring
 all_goals rfl
lemma M6(F1 E D:Fin 26->Xj Tet) (I H F G:ℕ) (C A B:ℤ) (s:ℕ): D5 F1 (λ l=>Vec26.add (E l) (D l)) I H F G C A B s=D5 F1 E I H F G C A B s+D5 F1 D I H F G C A B s:=by
 simp only[D5];split_ifs
 · simp only[IH,Xg,Wg,<-V6];exact S0 λ _ _ _=>by split_ifs<;>ring
 all_goals rfl
lemma Tm(a b c d:Bool) (A B C:Sz): (∑w,∑x,∑y,∑z,if a4 w x y z a b c d then g4 w x y z*(A w x y z+B w x y z)*C w x y z else 0) = (∑w,∑x,∑y,∑z,if a4 w x y z a b c d then g4 w x y z*A w x y z*C w x y z else 0) + (∑w,∑x,∑y,∑z,if a4 w x y z a b c d then g4 w x y z*B w x y z*C w x y z else 0):=by simp only[<-V6];exact SU λ _ _ _ _=>by split_ifs<;>ring
lemma US(a b c d:Bool) (A B C:Sz): (∑w,∑x,∑y,∑z,if a4 w x y z a b c d then g4 w x y z*C w x y z*(A w x y z+B w x y z) else 0) = (∑w,∑x,∑y,∑z,if a4 w x y z a b c d then g4 w x y z*C w x y z*A w x y z else 0) + (∑w,∑x,∑y,∑z,if a4 w x y z a b c d then g4 w x y z*C w x y z*B w x y z else 0):=by simp only[<-V6];exact SU λ _ _ _ _=>by split_ifs<;>ring
lemma L8(G H F2 A D:Fin 26->Xj Tet) (sMC B C E F:ℕ): DB (λ l=>Vec26.add (G l) (H l)) F2 A D sMC B C E F=DB G F2 A D sMC B C E F+DB H F2 A D sMC B C E F:=by simp only[DB,KE,NX];rw[<-V6];exact HZ λ _ _=>Tm ..
lemma L9(F1 G H A D:Fin 26->Xj Tet) (sMC B C E F:ℕ): DB F1 (λ l=>Vec26.add (G l) (H l)) A D sMC B C E F=DB F1 G A D sMC B C E F+DB F1 H A D sMC B C E F:=by simp only[DB,M6,NX];rw[<-V6];exact HZ λ _ _=>Tm ..
lemma MA(F1 F2 F G C:Fin 26->Xj Tet) (sMC A B D E:ℕ): DB F1 F2 (λ l=>Vec26.add (F l) (G l)) C sMC A B D E=DB F1 F2 F C sMC A B D E+DB F1 F2 G C sMC A B D E:=by simp only[DB,KE,NX];rw[<-V6];exact HZ λ _ _=>US ..
lemma SC{d m:ℕ} (F:Bool->Bool->Bool->Bool->ℕ->ℤ) (h:∀w x y z,DP d (F w x y z) m=0): DP d (λ t=>∑w,∑x,∑y,∑z,F w x y z t) m=0:=by rw[Gy];apply WK;intro _ _;rw[Gy];apply WK;intro _ _;rw[Gy];apply WK;intro _ _;rw[Gy];apply WK;intro _ _;exact h ..
lemma UT{m0 d1 d2:ℕ} (F1 F2:ℕ->SR) (G E F D:ℕ) (B C A:ℤ) (s:ℕ) (I:∀l:Fin 26,∀a b c:ℕ,a+b+c=s->∀m,m0<=m->DP (d1+1) (λ n=>((L7 (F1 n l) (cS E) (uS E)).get a b c:ℤ)) m=0) (J:∀l:Fin 26,∀a b c:ℕ,a+b+c<=4->((a:ℤ)+b+c=(s:ℤ)-B-C-A)->∀m,m0<=m->DP (d2+1) (λ n=>((L7 (F2 n l) (cS D) (uS D)).get a b c:ℤ)) m=0): ∀m,m0<=m->DP (d1+d2+1) (λ n=>(D5 (F1 n) (F2 n) G E F D B C A s:ℤ)) m=0:=by
 intro m hm;simp only[D5];split_ifs with hl1 _ hl2 _
 · simp only[Vs,Wq,Nat.cast_mul,Vq];rw[Gy];apply WK;intro _ _;rw[Gy];apply WK;intro _ _;rw[Gy];apply WK;intro _ _;split_ifs with H;exact SQ (d1+d2) rfl (I ⟨G,hl1⟩ _ _ _ H.1) (J ⟨F,hl2⟩ _ _ _ (by omega) (by omega)) m hm;exact FN _ m
 all_goals exact FN _ m
lemma JC{m0 D pTC pBC pML pMR:ℕ} (F1 F2 g Z:ℕ->Fin 26->Xj Tet) (T V U R:ℕ->ℕ) (sMC A B C M:ℕ) (q:∀l r:Fin 26,∀a b c:ℕ,a+b+c<=pTC->∀m,m0<=m->DP (T (a+b+c)+1) (λ n=>((B3 (F1 n l) (Bx r.1) (Bw r.1)).get a b c:ℤ)) m=0) (AC:∀l r:Fin 26,∀a b c:ℕ,a+b+c<=pBC->∀m,m0<=m->DP (V (a+b+c)+1) (λ n=>((B3 (F2 n l) (Bx r.1) (Bw r.1)).get a b c:ℤ)) m=0) (u:∀l r:Fin 26,∀a b c:ℕ,a+b+c<=pML->∀m,m0<=m->DP (U (a+b+c)+1) (λ n=>((B3 (g n l) (Bx r.1) (Bw r.1)).get a b c:ℤ)) m=0) (v:∀l r:Fin 26,∀a b c:ℕ,a+b+c<=pMR->∀m,m0<=m->DP (R (a+b+c)+1) (λ n=>((B3 (Z n l) (Bx r.1) (Bw r.1)).get a b c:ℤ)) m=0) (e:∀s ≤ 4-C6 A-sMC,∀H G:ℕ, (H:ℤ)=(s:ℤ)-((Cw C 0:ℤ)-Cw A 0)-((Cw C 1:ℤ)-Cw A 1)-((Cw C 2:ℤ)-Cw A 2) -> (G:ℤ)=((4-C6 A-sMC-s:ℕ):ℤ)-((CT B 0:ℤ)-CT A 0)-((CT B 1:ℤ)-CT A 1)-((CT B 2:ℤ)-CT A 2) -> H<=4->G<=4->s<=pTC/\H<=pBC/\4-C6 A-sMC-s<=pML/\G<=pMR/\T s+V H+U (4-C6 A-sMC-s)+R G<=D): ∀m,m0<=m->DP (D+1) (λ n=>DB (F1 n) (F2 n) (g n) (Z n) sMC A B C M) m=0:=by
 intro m hm;dsimp only[DB];set F:=4-C6 A-sMC;rw[Gy];apply WK;intro s hs;have p:s<=F:=by simp only[mem_range]at hs;omega
 have AB:∀(F1 F2:SR) W P S O (J d1 d2:ℤ) (k:ℕ),¬(0<=(k:ℤ)-(J+d1+d2)/\(k:ℤ)-(J+d1+d2)<=4)->D5 F1 F2 W P S O J d1 d2 k=0:=λ _ _ _ _ _ _ _ _ _ _ hb=>by
   simp only[D5];split_ifs
   · apply WK;intro _ _;apply WK;intro _ _;apply WK;intro _ _;split_ifs with hc;exact absurd (by omega) hb;rfl
   all_goals rfl
 have Q:∀(d1 d2:ℕ) (F1 F2:ℕ->SR) (W P S O:B4),(∀w x y z,P w x y z<26)->(∀w x y z,O w x y z<26)->∀(J L K:ℤ) (k j:ℕ),(j:ℤ)=(k:ℤ)-(J+L+K) ->
     (∀l r:Fin 26,∀a b c:ℕ,a+b+c=k->∀n,m0<=n->DP (d1+1) (λ t=>((L7 (F1 t l) (cS r.1) (uS r.1)).get a b c:ℤ)) n=0) ->
     (∀l r:Fin 26,∀a b c:ℕ,a+b+c=j->∀n,m0<=n->DP (d2+1) (λ t=>((L7 (F2 t l) (cS r.1) (uS r.1)).get a b c:ℤ)) n=0) ->
     ∀w x y z n,m0<=n->DP (d1+d2+1) (λ t=>FB (λ a b c d=>D5 (F1 t) (F2 t) (W a b c d) (P a b c d) (S a b c d) (O a b c d) J L K k) w x y z) n=0:=λ d1 d2 F1 F2 W P S O o AA J L K k j AH h1 h2 w x y z n I=>by
   simp only[FB];refine SC _ λ a b c d=>?_;by_cases E:((!a||w)&&(!b||x)&&(!c||y)&&(!d||z))=true
   · simp only[VK E];rw[GB,UT (m0:=m0) (d1:=d1) (d2:=d2) F1 F2 _ _ _ _ J L K k (λ l a b c h t i=>h1 l ⟨_,o ..⟩ a b c h t i) (λ l a b c _ h t i=>h2 l ⟨_,AA ..⟩ a b c (by omega) t i) n I,VY]
   · simp only[VJ E];exact FN _ n
 set drS:ℤ:=((Cw C 0:ℤ)-Cw A 0)+((Cw C 1:ℤ)-Cw A 1)+((Cw C 2:ℤ)-Cw A 2);set dcS:ℤ:=((CT B 0:ℤ)-CT A 0)+((CT B 1:ℤ)-CT A 1)+((CT B 2:ℤ)-CT A 2);by_cases N:(0<=(s:ℤ)-drS/\(s:ℤ)-drS<=4)/\(0<=((F-s:ℕ):ℤ)-dcS/\((F-s:ℕ):ℤ)-dcS<=4)
 · set H:=((s:ℤ)-drS).toNat;set G:=(((F-s:ℕ):ℤ)-dcS).toNat;have Y:=W9 N.1.1;have X:=W9 N.2.1;rcases e s p H G (by dsimp[drS,H]at Y ⊢;omega) (by dsimp[dcS,G]at X ⊢;omega) (by omega) (by omega) with⟨hp1,hp2,hp3,hp4,hD⟩
   refine SC _ λ w x y z=>?_;by_cases E:a4 w x y z (Es 0 A) (Es 1 B) (Es 2 C) (Es 3 M)=true
   · simp only[VK E,Wa];rw[GB]
     have f:=SQ ((T s+V H)+(U (F-s)+R G)) rfl
      (Q _ _ F1 F2 (λ t _ _ _=>q2 t (Dl 0 A) (Dm 0 A)) (λ _ t _ _=>q2 t (Dl 1 B) (Dm 1 B)) (λ _ _ t _=>q0 t (Dl 2 C) (Dm 2 C)) (λ _ _ _ t=>q0 t (Dl 3 M) (Dm 3 M)) (λ _ _ _ _=>SS ..) (λ _ _ _ _=>ST ..) _ _ _ s H Y (λ l r a b c h n I=>by simpa[h] using q l r a b c (by omega) n I) (λ l r a b c h n I=>by simpa[h] using AC l r a b c (by omega) n I) w x y z)
      (Q _ _ g Z (λ t _ _ _=>q2 t (Dv 0 A) (D2 0 A)) (λ _ _ t _=>q2 t (Dv 2 C) (D2 2 C)) (λ _ t _ _=>q0 t (Dv 1 B) (D2 1 B)) (λ _ _ _ t=>q0 t (Dv 3 M) (D2 3 M)) (λ _ _ _ _=>SS ..) (λ _ _ _ _=>ST ..) _ _ _ (F-s) G X (λ l r a b c h n I=>by simpa[h] using u l r a b c (by omega) n I) (λ l r a b c h n I=>by simpa[h] using v l r a b c (by omega) n I) w x y z)
     rw[Dx (by omega:(T s+V H)+(U (F-s)+R G)+1<=D+1) f m hm,VY]
   · simp only[VJ E];exact FN _ m
 · refine SC _ λ _ _ _ _=>?_;rcases not_and_or.mp N with h | h<;>(simp only[AB _ _ _ _ _ _ _ _ _ _ h,FB,Vq,VY,VX,VL,WL];exact FN _ m)
def DQ(m:ℕ) (hm:1<=m) (g:Fin (6+m)->Fin (6+m)->Bool) (C A D B:Fin m->Bool):Prop :=
 FS m m g/\(∀j:Fin m,C j=true->DY g 2 j=CB g ⟨0,by omega⟩ j)/\(∀j:Fin m,A j=true->D4 g 0 j=CB g ⟨m-1,by omega⟩ j) /\
 (∀i:Fin m,D i=true->Dr g i 2=CB g i ⟨0,by omega⟩)/\(∀i:Fin m,B i=true->Eg g i 0=CB g i ⟨m-1,by omega⟩) /\
 (∀p:Fin (6+m)×Fin (6+m),¬(3<=p.1.1/\p.1.1<3+m/\3<=p.2.1/\p.2.1<3+m)->∃q,Ce p q/\g q.1 q.2=g p.1 p.2)
abbrev IB{n:ℕ} (h:Fin n->Fin n->Bool) (i j:Fin n):Prop:=∃q,Ce (i,j) q/\h q.1 q.2=h i j
abbrev SP{B A:ℕ} (C D:Fin B->Bool) (L I:Fin A->Bool) (J E H G M u2 F K:Fin 8) (u v:Fin 3->ℕ) (s:ℕ) (p:S3 B×S3 A):Prop :=
 By p.1=s/\(∀r:Fin 3,u r+rS p.1 r=v r+rS p.2 r)/\HL 2 J E H G C D p.1/\HL 0 M u2 F K L I p.2
lemma RU(M:S3 3): EJ (B2 M).1=(M 0 0).toNat/\EF (B2 M).1=(M 0 1).toNat/\EK (B2 M).1=(M 0 2).toNat /\ EH (B2 M).1=(M 1 0).toNat/\EY (B2 M).1=(M 1 1).toNat/\EI (B2 M).1=(M 1 2).toNat /\ EL (B2 M).1=(M 2 0).toNat/\EM (B2 M).1=(M 2 1).toNat/\EN (B2 M).1=(M 2 2).toNat:=by simpa only[Eu] using Dh (B2 M).1
lemma Tn(a b c:Bool):BW (a.toNat+2*b.toNat+4*c.toNat) 0=a/\BW (a.toNat+2*b.toNat+4*c.toNat) 1=b/\BW (a.toNat+2*b.toNat+4*c.toNat) 2=c:=by cases a<;>cases b<;>cases c<;>decide
lemma To(M:S3 3) (r:Fin 3):Cw (B2 M).1 r.1=∑c:Fin 3,(M r c).toNat:=by fin_cases r<;>simp[Cw,Uk,RU]
lemma Tp(M:S3 3) (c:Fin 3):CT (B2 M).1 c.1=∑r:Fin 3,(M r c).toNat:=by fin_cases c<;>simp[CT,Uk,RU]
lemma Tq(M:S3 3):C6 (B2 M).1=By M:=by simp[C6,By,Uk,RU];ring
lemma S7{n:ℕ} (h:Fin n->Fin n->Bool) (i j:Fin n): IB h i j↔(∃_:i.1>0,h ⟨i.1-1,by omega⟩ j=h i j)\/(∃hi:i.1+1<n,h ⟨i.1+1,hi⟩ j=h i j)\/(∃_:j.1>0,h i ⟨j.1-1,by omega⟩=h i j)\/(∃hj:j.1+1<n,h i ⟨j.1+1,hj⟩=h i j):=by
 have:=i.isLt;have:=j.isLt;constructor
 · rintro⟨⟨A,B⟩,⟨hi,hj | hj⟩ | ⟨hj,hi | hi⟩,he⟩<;>(dsimp at hi hj;first | subst hi | subst hj)
   · right;right;right;exact⟨by omega,by rw[<-he];congr 1;exact Uf (by dsimp;omega)⟩
   · right;right;left;exact⟨by omega,by rw[<-he];congr 1;exact Uf (by dsimp;omega)⟩
   · right;left;exact⟨by omega,by rw[<-he];congr 1;exact Uf (by dsimp;omega)⟩
   · left;exact⟨by omega,by rw[<-he];congr 1;exact Uf (by dsimp;omega)⟩
 · rintro (⟨h0,e⟩ | ⟨h0,e⟩ | ⟨h0,e⟩ | ⟨h0,e⟩)
   · exact⟨(⟨i.1-1,by omega⟩,j),Or.inr ⟨rfl,Or.inr (by dsimp;omega)⟩,e⟩
   · exact⟨(⟨i.1+1,h0⟩,j),Or.inr ⟨rfl,Or.inl rfl⟩,e⟩
   · exact⟨(i,⟨j.1-1,by omega⟩),Or.inl ⟨rfl,Or.inr (by dsimp;omega)⟩,e⟩
   · exact⟨(i,⟨j.1+1,h0⟩),Or.inl ⟨rfl,Or.inl rfl⟩,e⟩
lemma Tr(P:Fin 3->Prop):(∀i:Fin 3,P i)↔P 0/\P 1/\P 2:=⟨λ h=>⟨h 0,h 1,h 2⟩,fun⟨h0,h1,h2⟩ i=>by fin_cases i<;>assumption⟩
lemma UU{O K D I A B F C q0 J q2 E L H G M N s1 s2 s3:Prop} (P:O↔A/\q0/\L/\N) (Q:K↔B/\J/\H/\s1) (S:D↔F/\q2/\G/\s2) (R:I↔C/\E/\M/\s3): (O/\K/\D/\I)↔A/\B/\F/\C/\q0/\J/\q2/\E/\L/\G/\H/\M/\N/\s1/\s2/\s3:=by rw[P,Q,S,R];exact Iff.of_eq (by ac_rfl)
lemma Ts{m:ℕ} (hm:1<=m) (g:G6 m):
  let B:=(B2 (DM g)).1;let D:=(B2 (DX g)).1;let E:=(B2 (DV g)).1;let C:=(B2 (Dg g)).1
  (∀p:F6 m×F6 m,((p.1.1<3\/3+m<=p.1.1)/\(p.2.1<3\/3+m<=p.2.1))->IB g p.1 p.2) ↔
  (Fy 0 B=true/\Fy 1 D=true/\Fy 2 E=true/\Fy 3 C=true /\
   (∀r:Fin 3,BW (Dm 0 B) r.1=true->DY g r ⟨0,by omega⟩=BW (Dl 0 B) r.1)/\(∀r:Fin 3,BW (Dm 1 D) r.1=true->DY g r ⟨m-1,by omega⟩=BW (Dl 1 D) r.1) /\
   (∀r:Fin 3,BW (Dm 2 E) r.1=true->D4 g r ⟨0,by omega⟩=BW (Dl 2 E) r.1)/\(∀r:Fin 3,BW (Dm 3 C) r.1=true->D4 g r ⟨m-1,by omega⟩=BW (Dl 3 C) r.1) /\
   (∀c:Fin 3,BW (D2 0 B) c.1=true->Dr g ⟨0,by omega⟩ c=BW (Dv 0 B) c.1)/\(∀c:Fin 3,BW (D2 2 E) c.1=true->Dr g ⟨m-1,by omega⟩ c=BW (Dv 2 E) c.1) /\
   (∀c:Fin 3,BW (D2 1 D) c.1=true->Eg g ⟨0,by omega⟩ c=BW (Dv 1 D) c.1)/\(∀c:Fin 3,BW (D2 3 C) c.1=true->Eg g ⟨m-1,by omega⟩ c=BW (Dv 3 C) c.1) /\
   (Es 0 B=true->DY g 2 ⟨0,by omega⟩=DM g 2 2\/Dr g ⟨0,by omega⟩ 2=DM g 2 2)/\(Es 1 D=true->DY g 2 ⟨m-1,by omega⟩=DX g 2 0\/Eg g ⟨0,by omega⟩ 0=DX g 2 0) /\
   (Es 2 E=true->D4 g 0 ⟨0,by omega⟩=DV g 0 2\/Dr g ⟨m-1,by omega⟩ 2=DV g 0 2)/\(Es 3 C=true->D4 g 0 ⟨m-1,by omega⟩=Dg g 0 0\/Eg g ⟨m-1,by omega⟩ 0=Dg g 0 0)):=by
 intro B D E C;have M:∀a b:Bool,(Nat.beq a.toNat b.toNat=true)↔(b=a):=λ a b=>by cases a<;>cases b<;>decide
 have N:∀a b:Bool,BW ((if a then 0 else 1)+(if b then 0 else 2)) 0=!a/\BW ((if a then 0 else 1)+(if b then 0 else 2)) 1=!b/\BW ((if a then 0 else 1)+(if b then 0 else 2)) 2=false:=λ a b=>by cases a<;>cases b<;>decide
 have Q:∀a b:Bool,BW ((if a then 0 else 2)+(if b then 0 else 4)) 0=false/\BW ((if a then 0 else 2)+(if b then 0 else 4)) 1=!a/\BW ((if a then 0 else 2)+(if b then 0 else 4)) 2=!b:=λ a b=>by cases a<;>cases b<;>decide
 have K:(∀p:F6 m×F6 m,((p.1.1<3\/3+m<=p.1.1)/\(p.2.1<3\/3+m<=p.2.1))->IB g p.1 p.2) ↔
    (∀r c:Fin 3,IB g ⟨r.1,by omega⟩ ⟨c.1,by omega⟩)/\(∀r c:Fin 3,IB g ⟨r.1,by omega⟩ ⟨3+m+c.1,by omega⟩) /\
    (∀r c:Fin 3,IB g ⟨3+m+r.1,by omega⟩ ⟨c.1,by omega⟩)/\(∀r c:Fin 3,IB g ⟨3+m+r.1,by omega⟩ ⟨3+m+c.1,by omega⟩):=by
  have L:∀ {a b c d:F6 m},a.1=c.1->b.1=d.1->IB g a b->IB g c d:=λ p q h=>by rwa[Uf p,Uf q]at h
  constructor
  · intro h;exact⟨λ r c=>h (⟨r.1,by omega⟩,⟨c.1,by omega⟩) ⟨Or.inl r.isLt,Or.inl c.isLt⟩,λ r c=>h (⟨r.1,by omega⟩,⟨3+m+c.1,by omega⟩) ⟨Or.inl r.isLt,Or.inr (by dsimp;omega)⟩,λ r c=>h (⟨3+m+r.1,by omega⟩,⟨c.1,by omega⟩) ⟨Or.inr (by dsimp;omega),Or.inl c.isLt⟩,λ r c=>h (⟨3+m+r.1,by omega⟩,⟨3+m+c.1,by omega⟩) ⟨Or.inr (by dsimp;omega),Or.inr (by dsimp;omega)⟩⟩
  · rintro⟨U,X,V,T⟩ ⟨i,j⟩ ⟨hi | hi,hj | hj⟩<;>(have:=i.isLt;have:=j.isLt;dsimp at hi hj)
    · exact U ⟨i.1,hi⟩ ⟨j.1,hj⟩
    · exact L rfl (by dsimp;omega) (X ⟨i.1,hi⟩ ⟨j.1-(3+m),by omega⟩)
    · exact L (by dsimp;omega) rfl (V ⟨i.1-(3+m),by omega⟩ ⟨j.1,hj⟩)
    · exact L (by dsimp;omega) (by dsimp;omega) (T ⟨i.1-(3+m),by omega⟩ ⟨j.1-(3+m),by omega⟩)
 have I:∀P:False->Prop,(∃h:False,P h)↔False:=λ _=>⟨fun⟨h,_⟩=>h,False.elim⟩;have J:∀P:True->Prop,(∃h:True,P h)↔P trivial:=λ _=>⟨fun⟨_,h⟩=>h,λ h=>⟨trivial,h⟩⟩;have A:∀ {P:Prop},P->(P↔True):=λ h=>⟨λ _=>trivial,λ _=>h⟩;have O:∀ {P:Prop},¬P->(P↔False):=λ h=>⟨h,False.elim⟩;have S:∀ {a b e:Prop},((¬(a\/b))->e)↔a\/b\/e:=fun {_ _ _}=>by tauto
 have W:∀ {a b e f:Prop},((¬(a\/b))->e\/f)↔a\/b\/e\/f:=fun {_ _ _ _}=>by tauto
 let G x y:=if F:x<6+m then if H:y<6+m then g ⟨x,F⟩ ⟨y,H⟩ else false else false;have R:∀x y F H,g ⟨x,F⟩ ⟨y,H⟩=G x y:=λ x y F H=>by simp[G,F,H]
 rw[K];refine UU ?_ ?_ ?_ ?_
 all_goals {
  simp only[B,D,E,C,Tr,DM,DX,DV,Dg,DY,D4,Dr,Eg,S7,Fy,Id,Fo,Fp,Hw,Dl,Dv,Dm,D2,Es,RU,Uh,Ui,Uj,Nat.reduceBEq,Vf,Vh,Vg,Vi,Va,↓reduceIte,N,Q];simp only[Tn,W4,Bool.eq_false_iff,ne_eq,Vb,Vj,M,Vw,Nat.reduceSub,Nat.reduceAdd,show 3+m+1-1=3+m by omega,show 3+m+2-1=3+m+1 by omega,show 3+m-1=2+m by omega,show 3+m+0=3+m by omega,show 3+m+1+1=3+m+2 by omega,show 3+(m-1)=2+m by omega,O (show ¬(0:ℕ)>0 by omega),A (show (1:ℕ)>0 by omega),A (show (2:ℕ)>0 by omega),A (show 3+m>0 by omega),A (show 3+m+1>0 by omega),A (show 3+m+2>0 by omega),A (show (1:ℕ)<6+m by omega),A (show (2:ℕ)<6+m by omega),A (show (3:ℕ)<6+m by omega),A (show 3+m+1<6+m by omega),A (show 3+m+2<6+m by omega),O (show ¬(3+m+2+1<6+m) by omega),I,J,false_or,VO,Wf,VD,VE,S,W,R]
  exact Iff.of_eq (by ac_rfl)
 }
lemma UV{m:ℕ} (hm:1<=m) {g:G6 m} {j1 x s y:Fin m->Bool} (hv:DQ m hm g j1 x s y): Ei (B2 (DM g)).1 (B2 (DX g)).1 (B2 (DV g)).1 (B2 (Dg g)).1+By (CB g)<=4:=by
 rcases hv with⟨l,_,_,_,_,S⟩;rcases (E1 g).mp l with⟨_,q,T,d⟩;rcases (Ts hm g).mp (λ p hp=>S p (by omega)) with⟨_,_,_,_,Y,R,P,X,W,Q,V,Z,_,_,_,_⟩
 set A:=(B2 (DM g)).1;set F:=(B2 (DX g)).1;set G:=(B2 (DV g)).1;set H:=(B2 (Dg g)).1;have M:∀(a b:Fin 8) (k:Fin 3),BW (a.1&&&b.1) k.1=(BW a.1 k.1&&BW b.1 k.1):=by decide
 have o:∀(f:Fin m->Bool) (B E C D:Fin 8) (k:Fin 3),(BW B.1 k.1=true->f ⟨0,by omega⟩=BW E.1 k.1)->(BW C.1 k.1=true->f ⟨m-1,by omega⟩=BW D.1 k.1)->(if BW (B.1&&&E.1) k.1||BW (C.1&&&D.1) k.1 then 1 else 0)<=∑j:Fin m,(f j).toNat:=by
  intro f B E C D k n e;split_ifs with h
  · rcases Vj _ _ |>.mp h with h | h
    · rw[M B E k,Vb]at h;exact (show 1=(f ⟨0,by omega⟩).toNat by rw[n h.1,h.2];rfl) ▸ Wb (f:=λ j=>(f j).toNat) (λ _ _=>Wi _) (V5 _)
    · rw[M C D k,Vb]at h;exact (show 1=(f ⟨m-1,by omega⟩).toNat by rw[e h.1,h.2];rfl) ▸ Wb (f:=λ j=>(f j).toNat) (λ _ _=>Wi _) (V5 _)
  · exact Wi _
 have N:∀(f1 f2:Fin m->Bool) (B E C D J L I K:Fin 8) u v (k:Fin 3),
    (BW B.1 k.1=true->f1 ⟨0,by omega⟩=BW E.1 k.1)->(BW C.1 k.1=true->f1 ⟨m-1,by omega⟩=BW D.1 k.1) ->
    (BW J.1 k.1=true->f2 ⟨0,by omega⟩=BW L.1 k.1)->(BW I.1 k.1=true->f2 ⟨m-1,by omega⟩=BW K.1 k.1) ->
    u+∑j,(f1 j).toNat=v+∑j,(f2 j).toNat ->
    max (if BW (B.1&&&E.1) k.1||BW (C.1&&&D.1) k.1 then 1 else 0) ((if BW (J.1&&&L.1) k.1||BW (I.1&&&K.1) k.1 then 1 else 0)+v-u)<=∑j,(f1 j).toNat:=λ f1 f2 B E C D J L I K _ _ k a0 z t w AE =>
  max_le (o f1 B E C D k a0 z) (by have:=o f2 J L I K k t w;omega)
 have O (r:Fin 3):=N (DY g r) (D4 g r) (fN 0 A) (fH 0 A) (fN 1 F) (fH 1 F) (fN 2 G) (fH 2 G) (fN 3 H) (fH 3 H) (Cw A r.1) (Cw G r.1) r (Y r) (R r) (P r) (X r) (by simpa[A,G,To] using T r)
 have U (c:Fin 3):=N (λ i=>Dr g i c) (λ i=>Eg g i c) (fW 0 A) (fV 0 A) (fW 2 G) (fV 2 G) (fW 1 F) (fV 1 F) (fW 3 H) (fV 3 H) (CT A c.1) (CT F c.1) c (W c) (Q c) (V c) (Z c) (by simpa[A,F,Tp] using d c)
 have AD:Kj A F G H<=By (DY g):=by have:=O 0;have:=O 1;have:=O 2;simp only[Kj,By,Uk,Uh,Ui,Uj]at *;omega
 have AF:Kk A F G H<=By (Dr g):=by have:=U 0;have:=U 1;have:=U 2;have:By (Dr g)=(∑i,(Dr g i 0).toNat)+(∑i,(Dr g i 1).toNat)+(∑i,(Dr g i 2).toNat):=(by simp only[By,Uk,V6]);simp only[Kk,Uh,Ui,Uj]at *;omega
 have AG:C6 A=By (DM g):=Tq (DM g);dsimp only[Ei];omega
def RV{m:ℕ} (G H F D:S3 3) (A I:S3 m) (E B:Fin m->Fin 3->Bool) (C:Fin m->Fin m->Bool):G6 m:=λ i j =>
 if hi1:i.1<3 then if hj1:j.1<3 then G ⟨i.1,hi1⟩ ⟨j.1,hj1⟩ else if hj2:j.1<3+m then A ⟨i.1,hi1⟩ ⟨j.1-3,by omega⟩ else H ⟨i.1,hi1⟩ ⟨j.1-(3+m),by omega⟩
 else if hi2:i.1<3+m then if hj1:j.1<3 then E ⟨i.1-3,by omega⟩ ⟨j.1,hj1⟩ else if hj2:j.1<3+m then C ⟨i.1-3,by omega⟩ ⟨j.1-3,by omega⟩ else B ⟨i.1-3,by omega⟩ ⟨j.1-(3+m),by omega⟩
 else if hj1:j.1<3 then F ⟨i.1-(3+m),by omega⟩ ⟨j.1,hj1⟩ else if hj2:j.1<3+m then I ⟨i.1-(3+m),by omega⟩ ⟨j.1-3,by omega⟩ else D ⟨i.1-(3+m),by omega⟩ ⟨j.1-(3+m),by omega⟩
lemma S8{m:ℕ} (g:G6 m):RV (DM g) (DX g) (DV g) (Dg g) (DY g) (D4 g) (Dr g) (Eg g) (CB g)=g:=by funext i j;simp only[RV,DM,DX,DV,Dg,DY,D4,Dr,Eg,CB];split_ifs<;>(congr 1<;>apply Uf<;>dsimp<;>omega)
lemma UG{m:ℕ} (G H F D:S3 3) (A I:S3 m) (E B:Fin m->Fin 3->Bool) (C:Fin m->Fin m->Bool):
  let g:=RV G H F D A I E B C
  DM g=G/\DX g=H/\DV g=F/\Dg g=D/\DY g=A/\D4 g=I/\Dr g=E/\Eg g=B/\CB g=C:=by
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals {funext a b;simp only[RV,DM,DX,DV,Dg,DY,D4,Dr,Eg,CB];have:=a.isLt;have:=b.isLt;split_ifs<;>first | omega | (congr 1<;>apply Uf<;>dsimp<;>omega)}
lemma S9{m:ℕ} (hm:1<=m) (g:G6 m) (j1 z w j4:Fin m->Bool):
   let D:=(B2 (DM g)).1;let F:=(B2 (DX g)).1;let G:=(B2 (DV g)).1;let H:=(B2 (Dg g)).1
   DQ m hm g j1 z w j4 ↔
     (Fy 0 D=true/\Fy 1 F=true/\Fy 2 G=true/\Fy 3 H=true)/\(∀r c:Fin 3,(DM g r c).toNat+(Dg g r c).toNat=(DX g r c).toNat+(DV g r c).toNat) /\
     (C6 D+By (DY g)+By (Dr g)+By (CB g)=4) /\
     (∀r:Fin 3,Cw D r.1+rS (DY g) r=Cw G r.1+rS (D4 g) r)/\(∀c:Fin 3,CT D c.1+rS (λ r i=>Dr g i r) c=CT F c.1+rS (λ r i=>Eg g i r) c) /\
     HL 2 (fH 0 D) (fN 0 D) (fH 1 F) (fN 1 F) (λ j=>CB g ⟨0,by omega⟩ j) j1 (DY g)/\HL 0 (fH 2 G) (fN 2 G) (fH 3 H) (fN 3 H) (λ j=>CB g ⟨m-1,by omega⟩ j) z (D4 g) /\
     HL 2 (fV 0 D) (fW 0 D) (fV 2 G) (fW 2 G) (λ i=>CB g i ⟨0,by omega⟩) w (λ c i=>Dr g i c)/\HL 0 (fV 1 F) (fW 1 F) (fV 3 H) (fW 3 H) (λ i=>CB g i ⟨m-1,by omega⟩) j4 (λ c i=>Eg g i c) /\
     (Es 0 D=true->DY g 2 ⟨0,by omega⟩=BW (Dl 0 D) 2\/Dr g ⟨0,by omega⟩ 2=BW (Dv 0 D) 2)/\(Es 1 F=true->DY g 2 ⟨m-1,by omega⟩=BW (Dl 1 F) 2\/Eg g ⟨0,by omega⟩ 0=BW (Dv 1 F) 0) /\
     (Es 2 G=true->D4 g 0 ⟨0,by omega⟩=BW (Dl 2 G) 0\/Dr g ⟨m-1,by omega⟩ 2=BW (Dv 2 G) 2)/\(Es 3 H=true->D4 g 0 ⟨m-1,by omega⟩=BW (Dl 3 H) 0\/Eg g ⟨m-1,by omega⟩ 0=BW (Dv 3 H) 0):=by
 intro D F G H
 have A:(∀r:Fin 3,BW (Dl 0 D) r.1=DM g r 2)/\(∀r:Fin 3,BW (Dl 1 F) r.1=DX g r 0)/\(∀r:Fin 3,BW (Dl 2 G) r.1=DV g r 2)/\(∀r:Fin 3,BW (Dl 3 H) r.1=Dg g r 0)/\(∀c:Fin 3,BW (Dv 0 D) c.1=DM g 2 c)/\(∀c:Fin 3,BW (Dv 2 G) c.1=DV g 0 c)/\(∀c:Fin 3,BW (Dv 1 F) c.1=DX g 2 c)/\(∀c:Fin 3,BW (Dv 3 H) c.1=Dg g 0 c):=by refine⟨?_,?_,?_,?_,?_,?_,?_,?_⟩;all_goals (intro r;fin_cases r<;>simp[D,F,G,H,Dl,Dv,RU,Tn])
 have E:∀ {h:G6 m} {a b c d x y:F6 m},a.1=c.1->b.1=d.1->h a b=h x y->h c d=h x y:=λ p q r=>by rw[<-Uf p,<-Uf q];exact r
 have K:∀h:G6 m,(∀(r:Fin 3) (j:Fin m),IB h ⟨r.1,by omega⟩ ⟨3+j.1,by omega⟩) ↔
     (∀(r:Fin 3) (j:Fin m),(∃_:r.1>0,DY h ⟨r.1-1,by omega⟩ j=DY h r j)\/(∃_:r.1<2,DY h ⟨r.1+1,by omega⟩ j=DY h r j)\/(r=2/\CB h ⟨0,by omega⟩ j=DY h r j)\/((if _:j.1=0 then DM h r 2 else DY h r ⟨j.1-1,by omega⟩)=DY h r j)\/((if _:j.1+1=m then DX h r 0 else DY h r ⟨j.1+1,by omega⟩)=DY h r j)):=λ h =>
   forall_congr' λ r=>forall_congr' λ j=>by
     rw[S7 h];have:=r.isLt;have:=j.isLt;constructor
     · rintro (⟨h0,e⟩ | ⟨h0,e⟩ | ⟨h0,e⟩ | ⟨h0,e⟩)
       · exact Or.inl ⟨h0,e⟩
       · by_cases AD:r.1<2;exact Or.inr (Or.inl ⟨AD,e⟩);exact Or.inr (Or.inr (Or.inl ⟨Uf (by dsimp;omega),E (by dsimp;omega) rfl e⟩))
       · right;right;right;left;split_ifs<;>exact E rfl (by dsimp;omega) e
       · right;right;right;right;split_ifs<;>exact E rfl (by dsimp;omega) e
     · rintro (⟨h0,e⟩ | ⟨h0,e⟩ | ⟨rfl,e⟩ | e | e)
       · exact Or.inl ⟨h0,e⟩
       · exact Or.inr (Or.inl ⟨by dsimp;omega,e⟩)
       · exact Or.inr (Or.inl ⟨by dsimp;omega,E rfl rfl e⟩)
       · right;right;left;refine⟨by dsimp;omega,?_⟩;split_ifs at e<;>exact E rfl (by dsimp;omega) e
       · right;right;right;refine⟨by dsimp;omega,?_⟩;split_ifs at e<;>exact E rfl (by dsimp;omega) e
 have L:∀h:G6 m,(∀(r:Fin 3) (j:Fin m),IB h ⟨3+m+r.1,by omega⟩ ⟨3+j.1,by omega⟩) ↔
     (∀(r:Fin 3) (j:Fin m),(∃_:r.1>0,D4 h ⟨r.1-1,by omega⟩ j=D4 h r j)\/(∃_:r.1<2,D4 h ⟨r.1+1,by omega⟩ j=D4 h r j)\/(r=0/\CB h ⟨m-1,by omega⟩ j=D4 h r j)\/((if _:j.1=0 then DV h r 2 else D4 h r ⟨j.1-1,by omega⟩)=D4 h r j)\/((if _:j.1+1=m then Dg h r 0 else D4 h r ⟨j.1+1,by omega⟩)=D4 h r j)):=λ h =>
   forall_congr' λ r=>forall_congr' λ j=>by
     rw[S7 h];have:=r.isLt;have:=j.isLt;constructor
     · rintro (⟨h0,e⟩ | ⟨h0,e⟩ | ⟨h0,e⟩ | ⟨h0,e⟩)
       · by_cases AI:r.1>0;exact Or.inl ⟨AI,E (by dsimp;omega) rfl e⟩;exact Or.inr (Or.inr (Or.inl ⟨Uf (by dsimp;omega),E (by dsimp;omega) rfl e⟩))
       · exact Or.inr (Or.inl ⟨by dsimp at h0;omega,E (by dsimp;omega) rfl e⟩)
       · right;right;right;left;split_ifs<;>exact E rfl (by dsimp;omega) e
       · right;right;right;right;split_ifs<;>exact E rfl (by dsimp;omega) e
     · rintro (⟨h0,e⟩ | ⟨h0,e⟩ | ⟨rfl,e⟩ | e | e)
       · exact Or.inl ⟨by dsimp;omega,E (by dsimp;omega) rfl e⟩
       · exact Or.inr (Or.inl ⟨by dsimp;omega,E (by dsimp;omega) rfl e⟩)
       · exact Or.inl ⟨by dsimp;omega,E (by dsimp;omega) rfl e⟩
       · right;right;left;refine⟨by dsimp;omega,?_⟩;split_ifs at e<;>exact E rfl (by dsimp;omega) e
       · right;right;right;refine⟨by dsimp;omega,?_⟩;split_ifs at e<;>exact E rfl (by dsimp;omega) e
 have J:(∀p:F6 m×F6 m,¬(3<=p.1.1/\p.1.1<3+m/\3<=p.2.1/\p.2.1<3+m)->IB g p.1 p.2) ↔
     (∀p:F6 m×F6 m,((p.1.1<3\/3+m<=p.1.1)/\(p.2.1<3\/3+m<=p.2.1))->IB g p.1 p.2) /\
     (∀(r:Fin 3) (j:Fin m),IB g ⟨r.1,by omega⟩ ⟨3+j.1,by omega⟩)/\(∀(r:Fin 3) (j:Fin m),IB g ⟨3+m+r.1,by omega⟩ ⟨3+j.1,by omega⟩) /\
     (∀(c:Fin 3) (i:Fin m),IB (λ a b=>g b a) ⟨c.1,by omega⟩ ⟨3+i.1,by omega⟩)/\(∀(c:Fin 3) (i:Fin m),IB (λ a b=>g b a) ⟨3+m+c.1,by omega⟩ ⟨3+i.1,by omega⟩):=by
   have f:∀a b c d:F6 m,Ce (a,b) (c,d)↔Ce (b,a) (d,c):=λ _ _ _ _=>by simp[Ce];tauto
   have P:∀a b,IB g a b↔IB (λ x y=>g y x) b a:=λ a b=>⟨fun⟨⟨p,q⟩,ha,he⟩=>⟨(q,p),(f ..).mpr ha,he⟩,fun⟨⟨p,q⟩,ha,he⟩=>⟨(q,p),(f ..).mp ha,he⟩⟩;have Q:∀ {a b c d:F6 m},a.1=c.1->b.1=d.1->IB g a b->IB g c d:=λ p q h=>by rwa[Uf p,Uf q]at h
   constructor
   · intro h;refine⟨λ p o=>h p (by omega),λ r j=>h (⟨r.1,by omega⟩,⟨3+j.1,by omega⟩) (by dsimp;have:=r.isLt;omega),λ r j=>h (⟨3+m+r.1,by omega⟩,⟨3+j.1,by omega⟩) (by dsimp;have:=r.isLt;omega),λ c i=>(P ..).mp (h (⟨3+i.1,by omega⟩,⟨c.1,by omega⟩) (by dsimp;have:=c.isLt;omega)),λ c i=>(P ..).mp (h (⟨3+i.1,by omega⟩,⟨3+m+c.1,by omega⟩) (by dsimp;have:=c.isLt;omega))⟩
   · rintro⟨O,AA,AH,AB,AC⟩ ⟨i,j⟩ o;dsimp only at o;have:=i.isLt;have:=j.isLt
     by_cases M:i.1<3
     · by_cases I:j.1<3;exact O (i,j) ⟨Or.inl M,Or.inl I⟩
       by_cases N:j.1<3+m;exact Q rfl (by dsimp;omega) (AA ⟨i.1,M⟩ ⟨j.1-3,by omega⟩)
       exact O (i,j) ⟨Or.inl M,Or.inr (by dsimp;omega)⟩
     · by_cases AF:i.1<3+m
       · by_cases I:j.1<3;exact Q (by dsimp;omega) rfl ((P ..).mpr (AB ⟨j.1,I⟩ ⟨i.1-3,by omega⟩))
         by_cases N:j.1<3+m;exact absurd ⟨by omega,AF,by omega,N⟩ o
         exact Q (by dsimp;omega) (by dsimp;omega) ((P ..).mpr (AC ⟨j.1-(3+m),by omega⟩ ⟨i.1-3,by omega⟩))
       · by_cases I:j.1<3;exact O (i,j) ⟨Or.inr (by dsimp;omega),Or.inl I⟩
         by_cases N:j.1<3+m;exact Q (by dsimp;omega) (by dsimp;omega) (AH ⟨i.1-(3+m),by omega⟩ ⟨j.1-3,by omega⟩)
         exact O (i,j) ⟨Or.inr (by dsimp;omega),Or.inr (by dsimp;omega)⟩
 have U:=A.1 2;have Z:=A.2.1 2;have Y:=A.2.2.1 0;have V:=A.2.2.2.1 0;have X:=A.2.2.2.2.1 2;have T:=A.2.2.2.2.2.1 2;have R:=A.2.2.2.2.2.2.1 0;have k:=A.2.2.2.2.2.2.2 0;dsimp only[Fin.val_zero,Fin.val_two]at U Z Y V X T R k;simp only[DQ,E1,J,Ts hm g,K g,L g,K (λ a b=>g b a),L (λ a b=>g b a),E7,fH,fN,fV,fW,D,F,G,H,Tq,To,Tp,A.1,A.2.1,A.2.2.1,A.2.2.2.1,A.2.2.2.2.1,A.2.2.2.2.2.1,A.2.2.2.2.2.2.1,A.2.2.2.2.2.2.2,U,Z,Y,V,X,T,R,k,Db];have S:∀c:Fin 3,DM (λ a b=>g b a) c 2=BW (Dv 0 D) c.1:=λ c=>(A.2.2.2.2.1 c).symm;have W:∀c:Fin 3,DV (λ a b=>g b a) c 2=BW (Dv 1 F) c.1:=λ c=>(A.2.2.2.2.2.2.1 c).symm;constructor
 · rintro⟨⟨l,t,B,C⟩,i1,i2,i3,i4,⟨n,v,u,s,h0,h1,h2,h3,v0,v1,v2,v3,c0,c1,c2,c3⟩,n1,n2,n3,n4⟩
   simp only[<-A.1]at n1;simp only[<-A.2.2.1]at n2;simp only[S]at n3;simp only[W]at n4;exact⟨⟨n,v,u,s⟩,l,t,B,C,⟨λ r B _=>h0 r B,λ r B _=>h1 r B,i1,n1⟩,⟨λ r B _=>h2 r B,λ r B _=>h3 r B,i2,n2⟩,⟨λ c C _=>v0 c C,λ c C _=>v1 c C,i3,n3⟩,⟨λ c C _=>v2 c C,λ c C _=>v3 c C,i4,n4⟩,c0,c1,c2,c3⟩
 · rintro⟨⟨n,v,u,s⟩,l,t,B,C,⟨h0,h1,i1,n1⟩,⟨h2,h3,i2,n2⟩,⟨v0,v1,i3,n3⟩,⟨v2,v3,i4,n4⟩,c0,c1,c2,c3⟩
   exact⟨⟨l,t,B,C⟩,i1,i2,i3,i4,⟨n,v,u,s,λ r B=>h0 r B hm,λ r B=>h1 r B hm,λ r B=>h2 r B hm,λ r B=>h3 r B hm,λ c C=>v0 c C hm,λ c C=>v1 c C hm,λ c C=>v2 c C hm,λ c C=>v3 c C hm,c0,c1,c2,c3⟩,by simp only[<-A.1];exact n1,by simp only[<-A.2.2.1];exact n2,by simp only[S];exact n3,by simp only[W];exact n4⟩
lemma Lg(x:Fin 8) (r:Fin 3):(x.1|||2^r.1)<8:=by revert x r;decide
lemma Q0(x:Fin 8) (k r:Fin 3):BW (x.1|||2^k.1) r.1=(BW x.1 r.1||(r==k)):=by revert x k r;decide
lemma Tt{m:ℕ} (hm:1<=m) (B:Fin 3) (L D R J:Fin 8) (I ne:Fin m->Bool) (S:S3 m): HL B L ⟨D.1|||2^B.1,Lg D B⟩ R J I ne S↔(HL B L D R J I ne S/\S B ⟨0,by omega⟩=BW L.1 B.1):=by
 simp only[HL,E7];constructor
 · rintro⟨C,E,F,G⟩;exact⟨⟨λ r A _=>C r (by rw[Q0,A];rfl) hm,E,F,G⟩,C B (by rw[Q0];simp) hm⟩
 · rintro⟨⟨C,E,F,G⟩,ht⟩;refine⟨λ r A H=>?_,E,F,G⟩;rw[Q0,Vj]at A;rcases A with A | A;exact C r A H;rw[VI]at A;subst A;exact ht
lemma Tu{m:ℕ} (hm:1<=m) (B:Fin 3) (L J R D:Fin 8) (I ne:Fin m->Bool) (S:S3 m): HL B L J R ⟨D.1|||2^B.1,Lg D B⟩ I ne S↔(HL B L J R D I ne S/\S B ⟨m-1,by omega⟩=BW R.1 B.1):=by
 simp only[HL,E7];constructor
 · rintro⟨E,C,F,G⟩;exact⟨⟨E,λ r A _=>C r (by rw[Q0,A];rfl) hm,F,G⟩,C B (by rw[Q0];simp) hm⟩
 · rintro⟨⟨E,C,F,G⟩,ht⟩;refine⟨E,λ r A H=>?_,F,G⟩;rw[Q0,Vj]at A;rcases A with A | A;exact C r A H;rw[VI]at A;subst A;exact ht
abbrev dF{m:ℕ} (A ne:Fin m->Bool):SR:=λ l=>C4 2 (cS l.1) (uS l.1) (List.ofFn λ j:Fin m=>(A j,ne j))
lemma fE{α:Type*} [Fintype α] {P Q:α->Prop} {d1:DecidablePred P} {d2:DecidablePred Q} (h:∀x,P x↔Q x): ((@Finset.filter _ P d1 univ).card:ℤ)=((@Finset.filter _ Q d2 univ).card:ℤ):=by apply congrArg (Nat.cast (R:=ℤ));apply congrArg card;ext x;simp only[mf];exact h x
open Classical in lemma Tv{m:ℕ} (hm:1<=m) (H:Fin 3) (L E R F:Fin 8) (J ne:Fin m->Bool) (a b c:ℕ) (M:a+b+c<=4):
  (L7 (C4 H L.1 E.1 (List.ofFn λ j:Fin m=>(J j,ne j))) R.1 F.1).get a b c =
   (univ.filter λ S:S3 m=>HL H L E R F J ne S/\rS S 0=a/\rS S 1=b/\rS S 2=c).card:=by
 let B:=List.ofFn λ j:Fin m=>(J j,ne j);have O:B.length=m:=by simp[B]
 rw[FJ H L E R F B (by omega) a b c M]
 let D (j:Fin m):Fin B.length:=⟨j.1,by have:=j.isLt;omega⟩
 let C (j:Fin B.length):Fin m:=⟨j.1,by have:=j.isLt;omega⟩
 have G:∀S:S3 B.length,(HL H L E R F (λ j=>(B[j.1]'j.isLt).1) (λ j=>(B[j.1]'j.isLt).2) S↔HL H L E R F J ne (λ r j=>S r (D j)))/\(∀r:Fin 3,rS S r=rS (λ r j=>S r (D j)) r):=by
  intro S;refine⟨?_,λ r=>WE (λ j _=>C j) (λ _ _=>V5 _) (λ _ _ _ _ h=>Uf (Fin.mk.inj h)) (λ j _=>⟨D j,V5 _,Uf rfl⟩) (λ _ _=>rfl)⟩;simp only[HL,E7];constructor
  all_goals {rintro⟨Q,T,N,U⟩;refine⟨λ r K _=>Q r K (by omega),λ r K _=>by convert T r K (by omega) using 2;exact Uf (by dsimp[D,C];omega),λ j P=>by have:=N ⟨j.1,by have:=j.isLt;omega⟩ (by simpa[B] using P);simpa[B] using this,λ r j=>by have:=U r ⟨j.1,by have:=j.isLt;omega⟩;simp only[B,U9,O]at this ⊢;convert this using 1⟩}
 refine Wk (λ S _ r j=>S r (D j)) (λ S A=>by simp only[mf]at A ⊢;exact⟨(G S).1.mp A.1,((G S).2 0).symm.trans A.2.1,((G S).2 1).symm.trans A.2.2.1,((G S).2 2).symm.trans A.2.2.2⟩) (λ _ _ _ _ h=>funext λ r=>funext λ j=>Vl (Vl h r) (C j)) λ S A=>⟨λ r j=>S r (C j),?_,by funext r j;rfl⟩
 simp only[mf]at A ⊢;have I:=G (λ r j=>S r (C j));rw[show (λ r j=>S r (C (D j)))=S from funext λ _=>funext λ _=>rfl]at I;exact⟨I.1.mpr A.1,(I.2 0).trans A.2.1,(I.2 1).trans A.2.2.1,(I.2 2).trans A.2.2.2⟩
open Classical in lemma UW{m:ℕ} (hm:1<=m) (L A R B:Fin 8) (D ne:Fin m->Bool) (a b c:ℕ) (E:a+b+c<=4):
  (L7 (C4 2 (Da L.1) (Da A.1) (List.ofFn λ j:Fin m=>(D j,ne j))) (Da R.1) (Da B.1)).get c b a =
   (univ.filter λ S:S3 m=>HL 0 L A R B D ne S/\rS S 0=a/\rS S 1=b/\rS S 2=c).card:=by
 let C:=List.ofFn λ j:Fin m=>(D j,ne j);have F:C.length=m:=by simp[C]
 rw[FJ 2 ⟨Da L.1,FY _⟩ ⟨Da A.1,FY _⟩ ⟨Da R.1,FY _⟩ ⟨Da B.1,FY _⟩ C (by omega) c b a (by omega),
   <-Ie L A R B C a b c,<-FJ 0 L A R B C (by omega) a b c E,Tv hm 0 L A R B D ne a b c E]
lemma UX(f:B4) (w x y z:Bool):FB (λ a b c d=>f a c b d) w x y z=FB f w y x z:=by simp only[FB,V2];cases w<;>cases x<;>cases y<;>cases z<;>simp<;>ring
lemma UY(w x y z a b c d:Bool): (∑t0,∑t1,∑t2,∑t3,if a4 t0 t1 t2 t3 w x y z then g4 t0 t1 t2 t3*(if(t0=true->a=false)/\(t1=true->b=false)/\(t2=true->c=false)/\(t3=true->d=false) then 1 else 0) else 0) = if(w=true->a=true)/\(x=true->b=true)/\(y=true->c=true)/\(z=true->d=true) then 1 else 0:=by revert w x y z a b c d;decide +kernel
open Classical in lemma UZ{α:Type*} (S:Finset α) (A C B D:α->Prop) (w x y z:Bool):
  FB (λ a b c d=>(S.filter λ p=>(a=true->¬A p)/\(b=true->¬C p)/\(c=true->¬B p)/\(d=true->¬D p)).card) w x y z =
  ((S.filter λ p=>(w=true->A p)/\(x=true->C p)/\(y=true->B p)/\(z=true->D p)).card:ℤ):=by
 have E:∀(k:Bool) (g:α->ℤ),(if k=true then ∑p∈S,g p else 0)=∑p∈S,if k=true then g p else 0:=λ k _=>by cases k<;>simp
 simp only[FB,WH,Vs,Wq,Vr,Vq,mul_sum,V2,E,<-V6];exact HZ λ p _=>by simpa only[V2,decide_eq_true_eq,VG] using UY w x y z (decide (A p)) (decide (C p)) (decide (B p)) (decide (D p))
open Classical in lemma Ua{Z i:ℕ} (AF:1<=Z) (AH:1<=i) (h e:Fin Z->Bool) (f g:Fin i->Bool)
   (K F D B H u2 J I:Fin 8) (AW:vU K F) (Aa:vU D B) (Ac:vU H u2) (AU:vU J I)
   (O T Q W:Bool) (AY:O=true->SV K F) (Ad:T=true->SV D B) (Ab:Q=true->SW H u2) (AT:W=true->SW J I)
   (u v:Fin 3->ℕ) (s:ℕ) (hs:u 0+u 1+u 2+s<=4):
   D5 (dF h e) (dF f g) (q2 O K.1 F.1) (q2 T D.1 B.1) (q0 Q H.1 u2.1) (q0 W J.1 I.1) ((v 0:ℤ)-u 0) ((v 1:ℤ)-u 1) ((v 2:ℤ)-u 2) s =
   (univ.filter λ p:S3 Z×S3 i=>SP h e f g K F D B H u2 J I u v s p /\
     (O=true->p.1 2 ⟨0,by omega⟩=BW K.1 2)/\(T=true->p.1 2 ⟨Z-1,by omega⟩=BW D.1 2)/\(Q=true->p.2 0 ⟨0,by omega⟩=BW H.1 0)/\(W=true->p.2 0 ⟨i-1,by omega⟩=BW J.1 0)).card:=by
 set l1:=q2 O K.1 F.1;set G:=q2 T D.1 B.1;set l2:=q0 Q H.1 u2.1;set E:=q0 W J.1 I.1;have AJ:l1<26:=SS ..;have l:G<26:=SS ..;have AG:l2<26:=ST ..;have q:E<26:=ST ..;let Qz:Fin 8:=if O then ⟨F.1|||4,Lg F 2⟩ else F;let AD:Fin 8:=if T then ⟨B.1|||4,Lg B 2⟩ else B;let S6:Fin 8:=if Q then ⟨u2.1|||1,Lg u2 0⟩ else u2;let AK:Fin 8:=if W then ⟨I.1|||1,Lg I 0⟩ else I
 have n:∀(C U:Fin 8) (t:Bool),(U.1&&&D7 C.1)=U.1->(t=true->((U.1|||4)&&&D7 C.1)=(U.1|||4))->cS (q2 t C.1 U.1)=C.1/\uS (q2 t C.1 U.1)=(if t then ⟨U.1|||4,Lg U 2⟩ else U).1 :=
   λ C U t hU ht=>by cases t<;>simp only[q2,Va,↓reduceIte];exact FA _ _ C.isLt U.isLt hU;exact FA _ _ C.isLt (Lg U 2) (ht rfl)
 have w:∀(C U:Fin 8) (t:Bool),(U.1&&&D7 C.1)=U.1->(t=true->((U.1|||1)&&&D7 C.1)=(U.1|||1))->cS (q0 t C.1 U.1)=Da C.1/\uS (q0 t C.1 U.1)=Da (if t then ⟨U.1|||1,Lg U 0⟩ else U).1 :=
   λ C U t hU ht=>by cases t<;>simp only[q0,Va,↓reduceIte];exact FA _ _ (FY _) (FY _) (He C U hU);exact FA _ _ (FY _) (FY _) (He C ⟨U.1|||1,Lg U 0⟩ (ht rfl))
 have Y:=n K F O AW AY;have X:=n D B T Aa Ad;have h3:=w H u2 Q Ac Ab;have h4:=w J I W AU AT
 have d:∀ {m:ℕ} (hm:1<=m) (A:Fin 3) (L U R V:Fin 8) (r ne:Fin m->Bool) (ta z:Bool) (S:S3 m),
     HL A L (if ta then ⟨U.1|||2^A.1,Lg U A⟩ else U) R (if z then ⟨V.1|||2^A.1,Lg V A⟩ else V) r ne S ↔
     (HL A L U R V r ne S/\(ta=true->S A ⟨0,by omega⟩=BW L.1 A.1)/\(z=true->S A ⟨m-1,by omega⟩=BW R.1 A.1)):=λ hm A L U R V r ne ta z S=>by
   cases ta<;>cases z<;>simp only[Va,↓reduceIte,Wf,We,VD,VE]
   · exact Tu hm A L U R V r ne S
   · exact Tt hm A L U R V r ne S
   · rw[Tt hm,Tu hm];exact⟨fun⟨⟨a,b⟩,c⟩=>⟨a,c,b⟩,fun⟨a,c,b⟩=>⟨⟨a,b⟩,c⟩⟩
 simp only[D5,AJ,l,AG,q,↓reduceDIte];let P (p:S3 Z×S3 i):=SP h e f g K F D B H u2 J I u v s p/\(O=true->p.1 2 ⟨0,by omega⟩=BW K.1 2)/\(T=true->p.1 2 ⟨Z-1,by omega⟩=BW D.1 2)/\(Q=true->p.2 0 ⟨0,by omega⟩=BW H.1 0)/\(W=true->p.2 0 ⟨i-1,by omega⟩=BW J.1 0)
 have N:∀S:S3 Z,By S=rS S 0+rS S 1+rS S 2:=λ _=>by simp[By,rS,Db,Uk]
 set d0:ℤ:=(v 0:ℤ)-u 0;set d1:ℤ:=(v 1:ℤ)-u 1;set d2:ℤ:=(v 2:ℤ)-u 2
 have AB:∀a b c:Fin 5,(if a.1+b.1+c.1=s/\0<=(a.1:ℤ)-d0/\0<=(b.1:ℤ)-d1/\0<=(c.1:ℤ)-d2/\((a.1:ℤ)-d0)+((b.1:ℤ)-d1)+((c.1:ℤ)-d2)<=4 then (L7 (dF h e ⟨l1,AJ⟩) (cS G) (uS G)).get a.1 b.1 c.1*(L7 (dF f g ⟨l2,AG⟩) (cS E) (uS E)).get ((c.1:ℤ)-d2).toNat ((b.1:ℤ)-d1).toNat ((a.1:ℤ)-d0).toNat else 0)=(univ.filter λ p=>P p/\rS p.1 0=a.1/\rS p.1 1=b.1/\rS p.1 2=c.1).card:=by
   intro a b c;by_cases M:a.1+b.1+c.1=s/\0<=(a.1:ℤ)-d0/\0<=(b.1:ℤ)-d1/\0<=(c.1:ℤ)-d2/\((a.1:ℤ)-d0)+((b.1:ℤ)-d1)+((c.1:ℤ)-d2)<=4
   · simp only[VK M,dF,l1,G,l2,E,Y.1,Y.2,X.1,X.2,h3.1,h3.2,h4.1,h4.2];rw[Tv AF 2 K Qz D AD h e a.1 b.1 c.1 (by omega),UW AH H S6 J AK f g _ _ _ (by omega),<-card_product]
     congr 1;ext ⟨S1,S2⟩;simp only[V9,mf,P,SP];have j:∀ {x y u0 v0 k:ℕ},x=k->y=((k:ℤ)-((v0:ℤ)-u0)).toNat->0<=(k:ℤ)-((v0:ℤ)-u0)->u0+x=v0+y:=λ _ _ _=>by omega
     have o:∀ {x y u0 v0 k:ℕ},u0+x=v0+y->x=k->0<=(k:ℤ)-((v0:ℤ)-u0)->y=((k:ℤ)-((v0:ℤ)-u0)).toNat:=λ _ _ _=>by omega
     have AI:=d AF 2 K F D B h e O T S1;have AE:=d AH 0 H u2 J I f g Q W S2;simp only[Uj,Uh,show (2:ℕ)^2=4 by rfl,show (2:ℕ)^0=1 by rfl]at AI AE
     rw[show Qz=_ from rfl,show AD=_ from rfl,show S6=_ from rfl,show AK=_ from rfl,AI,AE,N S1];simp only[Tr];constructor
     · rintro⟨⟨⟨a1,a2,a3⟩,r0,G,E⟩,⟨⟨b1,b2,b3⟩,q0,q1,q2⟩⟩;exact⟨⟨⟨by rw[r0,G,E];exact M.1,⟨j r0 q0 M.2.1,j G q1 M.2.2.1,j E q2 M.2.2.2.1⟩,a1,b1⟩,a2,a3,b2,b3⟩,r0,G,E⟩
     · rintro⟨⟨⟨_,⟨Ae,l,q⟩,a1,b1⟩,a2,a3,b2,b3⟩,r0,G,E⟩;exact⟨⟨⟨a1,a2,a3⟩,r0,G,E⟩,⟨⟨b1,b2,b3⟩,o Ae r0 M.2.1,o l G M.2.2.1,o q E M.2.2.2.1⟩⟩
   · simp only[VJ M];symm;rw[WI,WJ];intro ⟨S1,S2⟩ hm;simp only[mf,P,SP]at hm;rcases hm with⟨⟨⟨_,hr,_⟩,_⟩,_,_,_⟩
     have:=N S1;have:=hr 0;have:=hr 1;have:=hr 2;exact M ⟨by omega,by omega,by omega,by omega,by omega⟩
 simp_rw[AB];rw[show (∑a:Fin 5,∑b:Fin 5,∑c:Fin 5,(univ.filter λ p=>P p/\rS p.1 0=a.1/\rS p.1 1=b.1/\rS p.1 2=c.1).card)=∑x:Fin 5×Fin 5×Fin 5,(univ.filter λ p=>P p/\rS p.1 0=x.1.1/\rS p.1 1=x.2.1.1/\rS p.1 2=x.2.2.1).card by simp[Vz],<-WW]
 · congr 1;ext p;simp only[WX,V5,VD,mf];exact⟨fun⟨_,hp,_⟩=>hp,λ hp=>by have:=N p.1;have:=hp.1.1;exact⟨(⟨rS p.1 0,by omega⟩,⟨rS p.1 1,by omega⟩,⟨rS p.1 2,by omega⟩),hp,rfl,rfl,rfl⟩⟩
 · intro x _ y _ AZ;dsimp only[Function.onFun];rw[WR];intro p Y X;simp only[mf]at Y X;exact AZ (by ext<;>[exact Y.2.1.symm.trans X.2.1;exact Y.2.2.1.symm.trans X.2.2.1;exact Y.2.2.2.symm.trans X.2.2.2])
open Classical in lemma Tw{C B:ℕ} (i:1<=C) (W:1<=B) (N L:Fin C->Bool) (M O:Fin B->Bool)
   (G J D I E u2 F K:Fin 8) (e:vU G J) (V:vU D I) (Y:vU E u2) (X:vU F K)
   (u v:Fin 3->ℕ) (s:ℕ) (k:u 0+u 1+u 2+s<=4) (w x y z:Bool)
   (Z:w=true->SV G J) (f:x=true->SV D I) (U:y=true->SW E u2) (g:z=true->SW F K):
   FB (λ a b c d=>D5 (dF N L) (dF M O) (q2 a G.1 J.1) (q2 b D.1 I.1) (q0 c E.1 u2.1) (q0 d F.1 K.1) ((v 0:ℤ)-u 0) ((v 1:ℤ)-u 1) ((v 2:ℤ)-u 2) s) w x y z =
   ((univ.filter λ p:S3 C×S3 B=>SP N L M O G J D I E u2 F K u v s p /\
     (w=true->p.1 2 ⟨0,by omega⟩≠BW G.1 2)/\(x=true->p.1 2 ⟨C-1,by omega⟩≠BW D.1 2)/\(y=true->p.2 0 ⟨0,by omega⟩≠BW E.1 0)/\(z=true->p.2 0 ⟨B-1,by omega⟩≠BW F.1 0)).card:ℤ):=by
 let S:=univ.filter (SP N L M O G J D I E u2 F K u v s);let T (p:S3 C×S3 B):=p.1 2 ⟨0,by omega⟩≠BW G.1 2;let P (p:S3 C×S3 B):=p.1 2 ⟨C-1,by omega⟩≠BW D.1 2
 let R (p:S3 C×S3 B):=p.2 0 ⟨0,by omega⟩≠BW E.1 0;let Q (p:S3 C×S3 B):=p.2 0 ⟨B-1,by omega⟩≠BW F.1 0
 have H:∀ {t b:Bool},(!t||b)=true->t=true->b=true:=λ h j=>by subst j;simpa using h
 refine Eq.trans ?_ ((UZ S T P R Q w x y z).trans ?_)
 · simp only[FB];refine SU λ a b c d=>?_;by_cases A:a4 a b c d w x y z=true
   · simp only[VK A];simp only[a4,Vb]at A;rw[Ua i W N L M O G J D I E u2 F K e V Y X a b c d (λ h=>Z (H A.1.1.1 h)) (λ h=>f (H A.1.1.2 h)) (λ h=>U (H A.1.2 h)) (λ h=>g (H A.2 h)) u v s k];congr 1;simp only[S,filter_filter];exact fE λ _=>by simp only[T,P,R,Q,not_not]
   · simp only[VJ A]
 · simp only[S,filter_filter];exact fE λ _=>by simp only[T,P,R,Q]
open Classical in lemma Ub{H G:ℕ} (R:1<=H) (O:1<=G) (I K:Fin H->Bool) (L J:Fin G->Bool) (A D B C:Fin 512) (s:ℕ) (U:C6 A.1+s<=4) (w x y z:Bool) (F:a4 w x y z (Es 0 A.1) (Es 1 D.1) (Es 2 B.1) (Es 3 C.1)=true):
  FB (λ a b c d=>D5 (dF I K) (dF L J) (q2 a (Dl 0 A.1) (Dm 0 A.1)) (q2 b (Dl 1 D.1) (Dm 1 D.1)) (q0 c (Dl 2 B.1) (Dm 2 B.1)) (q0 d (Dl 3 C.1) (Dm 3 C.1)) ((Cw B.1 0:ℤ)-Cw A.1 0) ((Cw B.1 1:ℤ)-Cw A.1 1) ((Cw B.1 2:ℤ)-Cw A.1 2) s) w x y z =
  ((univ.filter λ p:S3 H×S3 G=>SP I K L J (fH 0 A.1) (fN 0 A.1) (fH 1 D.1) (fN 1 D.1) (fH 2 B.1) (fN 2 B.1) (fH 3 C.1) (fN 3 C.1) (λ r=>Cw A.1 r.1) (λ r=>Cw B.1 r.1) s p /\
   (w=true->p.1 2 ⟨0,by omega⟩≠BW (Dl 0 A.1) 2)/\(x=true->p.1 2 ⟨H-1,by omega⟩≠BW (Dl 1 D.1) 2)/\(y=true->p.2 0 ⟨0,by omega⟩≠BW (Dl 2 B.1) 0)/\(z=true->p.2 0 ⟨G-1,by omega⟩≠BW (Dl 3 C.1) 0)).card:ℤ):=by
 rcases Jl 0 A with⟨T,P,_⟩;rcases Jl 1 D with⟨s1,N,_⟩;rcases Jl 2 B with⟨s2,M,_⟩;rcases Jl 3 C with⟨s3,Q,_⟩;simp only[a4,Vb]at F;have E:∀ {b c:Bool},(!b||c)=true->b=true->c=true:=λ h S=>by subst S;simpa using h
 exact Tw R O I K L J (fH 0 A.1) (fN 0 A.1) (fH 1 D.1) (fN 1 D.1) (fH 2 B.1) (fN 2 B.1) (fH 3 C.1) (fN 3 C.1) T s1 s2 s3 (λ r=>Cw A.1 r.1) (λ r=>Cw B.1 r.1) s (by have:=GC A.1;dsimp only[Fin.val_zero,Fin.val_one,Fin.val_two];omega) w x y z (λ h=>P (E F.1.1.1 h)) (λ h=>N (E F.1.1.2 h)) (λ h=>M (E F.1.2 h)) (λ h=>Q (E F.2 h))
open Classical in lemma Uc{H G:ℕ} (R:1<=H) (O:1<=G) (I K:Fin H->Bool) (L J:Fin G->Bool) (A B D C:Fin 512) (s:ℕ) (U:C6 A.1+s<=4) (w x y z:Bool) (F:a4 w x y z (Es 0 A.1) (Es 1 B.1) (Es 2 D.1) (Es 3 C.1)=true):
  FB (λ a b c d=>D5 (dF I K) (dF L J) (q2 a (Dv 0 A.1) (D2 0 A.1)) (q2 c (Dv 2 D.1) (D2 2 D.1)) (q0 b (Dv 1 B.1) (D2 1 B.1)) (q0 d (Dv 3 C.1) (D2 3 C.1)) ((CT B.1 0:ℤ)-CT A.1 0) ((CT B.1 1:ℤ)-CT A.1 1) ((CT B.1 2:ℤ)-CT A.1 2) s) w x y z =
  ((univ.filter λ p:S3 H×S3 G=>SP I K L J (fV 0 A.1) (fW 0 A.1) (fV 2 D.1) (fW 2 D.1) (fV 1 B.1) (fW 1 B.1) (fV 3 C.1) (fW 3 C.1) (λ c=>CT A.1 c.1) (λ c=>CT B.1 c.1) s p /\
   (w=true->p.1 2 ⟨0,by omega⟩≠BW (Dv 0 A.1) 2)/\(y=true->p.1 2 ⟨H-1,by omega⟩≠BW (Dv 2 D.1) 2)/\(x=true->p.2 0 ⟨0,by omega⟩≠BW (Dv 1 B.1) 0)/\(z=true->p.2 0 ⟨G-1,by omega⟩≠BW (Dv 3 C.1) 0)).card:ℤ):=by
 rcases Jl 0 A with⟨_,_,T,P⟩;rcases Jl 1 B with⟨_,_,s1,N⟩;rcases Jl 2 D with⟨_,_,s2,M⟩;rcases Jl 3 C with⟨_,_,s3,Q⟩;simp only[a4,Vb]at F;have E:∀ {b c:Bool},(!b||c)=true->b=true->c=true:=λ h S=>by subst S;simpa using h
 rw[UX];exact Tw R O I K L J (fV 0 A.1) (fW 0 A.1) (fV 2 D.1) (fW 2 D.1) (fV 1 B.1) (fW 1 B.1) (fV 3 C.1) (fW 3 C.1) T s2 s1 s3 (λ c=>CT A.1 c.1) (λ c=>CT B.1 c.1) s (by have:=GD A.1;dsimp only[Fin.val_zero,Fin.val_one,Fin.val_two];omega) w y x z (λ h=>P (E F.1.1.1 h)) (λ h=>M (E F.1.2 h)) (λ h=>N (E F.1.1.2 h)) (λ h=>Q (E F.2 h))
open Classical in lemma Fz{m:ℕ} (hm:1<=m) (D:Fin m->Fin m->Bool) (T Q R S:Fin m->Bool) (A B C E:Fin 512)
   (Aa:Fy 0 A.1=true/\Fy 1 B.1=true/\Fy 2 C.1=true/\Fy 3 E.1=true)
   (n:∀r c:Fin 3,(C1 A.1 r c).toNat+(C1 E.1 r c).toNat=(C1 B.1 r c).toNat+(C1 C.1 r c).toNat) (Aj:C6 A.1+By D<=4):
   let s1:=List.ofFn (λ j:Fin m=>(D ⟨0,by omega⟩ j,T j))
   let s2:=List.ofFn (λ j:Fin m=>(D ⟨m-1,by omega⟩ j,Q j))
   let s3:=List.ofFn (λ i:Fin m=>(D i ⟨0,by omega⟩,R i))
   let s4:=List.ofFn (λ i:Fin m=>(D i ⟨m-1,by omega⟩,S i))
   let F1 (l:Fin 26):=C4 2 (Bx l.1) (Bw l.1) s1;let F2 (l:Fin 26):=C4 2 (Bx l.1) (Bw l.1) s2;let F3 (l:Fin 26):=C4 2 (Bx l.1) (Bw l.1) s3;let F4 (l:Fin 26):=C4 2 (Bx l.1) (Bw l.1) s4
   ((univ.filter (λ g:Fin (6+m)->Fin (6+m)->Bool=>CB g=D/\B2 (DM g)=A/\B2 (DX g)=B/\B2 (DV g)=C/\B2 (Dg g)=E/\DQ m hm g T Q R S)).card:ℤ) =
     DB F1 F2 F3 F4 (By D) A.1 B.1 C.1 E.1:=by
 dsimp only;set sMC:=By D;set F:=4-C6 A.1-sMC;let Y s:=SP (λ j=>D ⟨0,by omega⟩ j) T (λ j=>D ⟨m-1,by omega⟩ j) Q (fH 0 A.1) (fN 0 A.1) (fH 1 B.1) (fN 1 B.1) (fH 2 C.1) (fN 2 C.1) (fH 3 E.1) (fN 3 E.1) (λ r=>Cw A.1 r.1) (λ r=>Cw C.1 r.1) s
 let f t:=SP (λ i=>D i ⟨0,by omega⟩) R (λ i=>D i ⟨m-1,by omega⟩) S (fV 0 A.1) (fW 0 A.1) (fV 2 C.1) (fW 2 C.1) (fV 1 B.1) (fW 1 B.1) (fV 3 E.1) (fW 3 E.1) (λ c=>CT A.1 c.1) (λ c=>CT B.1 c.1) t
 let O (k:Fin 4) (p:S3 m×S3 m):=match k with | 0=>p.1 2 ⟨0,by omega⟩=BW (Dl 0 A.1) 2 | 1=>p.1 2 ⟨m-1,by omega⟩=BW (Dl 1 B.1) 2 | 2=>p.2 0 ⟨0,by omega⟩=BW (Dl 2 C.1) 0 | 3=>p.2 0 ⟨m-1,by omega⟩=BW (Dl 3 E.1) 0
 let P (k:Fin 4) (p:S3 m×S3 m):=match k with | 0=>p.1 2 ⟨0,by omega⟩=BW (Dv 0 A.1) 2 | 1=>p.2 0 ⟨0,by omega⟩=BW (Dv 1 B.1) 0 | 2=>p.1 2 ⟨m-1,by omega⟩=BW (Dv 2 C.1) 2 | 3=>p.2 0 ⟨m-1,by omega⟩=BW (Dv 3 E.1) 0
 have AN:(univ.filter λ g:G6 m=>CB g=D/\B2 (DM g)=A/\B2 (DX g)=B/\B2 (DV g)=C/\B2 (Dg g)=E/\DQ m hm g T Q R S).card =
     ∑s∈range (F+1),(univ.filter λ x:(S3 m×S3 m)×(S3 m×S3 m)=>Y s x.1/\f (F-s) x.2/\(Es 0 A.1=true->O 0 x.1\/P 0 x.2)/\(Es 1 B.1=true->O 1 x.1\/P 1 x.2)/\(Es 2 C.1=true->O 2 x.1\/P 2 x.2)/\(Es 3 E.1=true->O 3 x.1\/P 3 x.2)).card:=by
   rw[<-WW]
   · apply Wk (λ g _=>((DY g,D4 g),(λ c i=>Dr g i c,λ c i=>Eg g i c)))
     · intro g hg;simp only[mf]at hg;rcases hg with⟨Ac,Ae,AZ,AW,Ad,hv⟩;rcases (S9 hm g T Q R S).mp hv with⟨_,_,o,H,N,J,K,I,L,V,X,W,U⟩;simp only[Ae,AZ,AW,Ad,Ac]at o H N J K I L V X W U
       have:By (λ c i=>Dr g i c)=By (Dr g):=by simp only[By];exact WC
       refine mem_biUnion.mpr ⟨By (DY g),mem_range.mpr (by omega),?_⟩
       simp only[mf,Y,f,SP,O,P];exact⟨⟨trivial,H,J,K⟩,⟨by omega,N,I,L⟩,V,X,W,U⟩
     · intro g1 M g2 G e;simp only[mf]at M G;simp only[Um]at e;have q:∀u M2:S3 3,B2 u=B2 M2->u=M2:=λ u M2 h=>funext λ r=>funext λ c=>by rw[<-Eu u r c,<-Eu M2 r c,h]
       rw[<-S8 g1,<-S8 g2,q _ _ (M.2.1.trans G.2.1.symm),q _ _ (M.2.2.1.trans G.2.2.1.symm),q _ _ (M.2.2.2.1.trans G.2.2.2.1.symm),q _ _ (M.2.2.2.2.1.trans G.2.2.2.2.1.symm),e.1.1,e.1.2,show Dr g1=Dr g2 from funext λ i=>funext λ c=>Vl (Vl e.2.1 c) i,show Eg g1=Eg g2 from funext λ i=>funext λ c=>Vl (Vl e.2.2 c) i,M.1.trans G.1.symm]
     · intro x hx;rcases mem_biUnion.mp hx with⟨s,hs,AK⟩;simp only[mem_range]at hs;simp only[mf,Y,f,SP,O,P]at AK;rcases AK with⟨⟨Ai,H,J,K⟩,⟨hsML,N,I,L⟩,V,X,W,U⟩;let g:=RV (C1 A.1) (C1 B.1) (C1 C.1) (C1 E.1) x.1.1 x.1.2 (λ i c=>x.2.1 c i) (λ i c=>x.2.2 c i) D;rcases UG (C1 A.1) (C1 B.1) (C1 C.1) (C1 E.1) x.1.1 x.1.2 (λ i c=>x.2.1 c i) (λ i c=>x.2.2 c i) D with⟨AE,AB,AC,AF,AD,AJ,Z,AG,AI⟩;have e0:B2 (DM g)=A:=by rw[AE,FT]
       have e1:B2 (DX g)=B:=by rw[AB,FT]
       have e2:B2 (DV g)=C:=by rw[AC,FT]
       have e3:B2 (Dg g)=E:=by rw[AF,FT]
       refine⟨g,?_,by dsimp only[g];rw[AD,AJ,Z,AG]⟩;simp only[mf];refine⟨AI,e0,e1,e2,e3,?_⟩
       apply (S9 hm g T Q R S).mpr;have AR:By (Dr g)=By x.2.1:=by dsimp only[g];rw[Z];simp only[By];exact WC
       simp only[e0,e1,e2,e3,AR];dsimp only[g];simp only[AE,AB,AC,AF,AD,AJ,Z,AG,AI];exact⟨Aa,n,by omega,H,N,J,K,I,L,V,X,W,U⟩
   · intro _ _ _ _ Ab;dsimp only[Function.onFun];rw[WR];intro x M G;simp only[mf,Y,SP]at M G;exact Ab (M.1.1.symm.trans G.1.1)
 rw[AN,Vs];dsimp only[DB];apply HZ;intro s hs;have Al:s<=F:=by simp only[mem_range]at hs;omega
 refine (fE λ _=>Iff.rfl).trans ((UF (Es 0 A.1) (Es 1 B.1) (Es 2 C.1) (Es 3 E.1) O P (Y s) (f (F-s))).trans ?_);refine SU λ w x y z=>?_;by_cases v:a4 w x y z (Es 0 A.1) (Es 1 B.1) (Es 2 C.1) (Es 3 E.1)=true
 · simp only[VK v];have hH:=Ub hm hm (λ j=>D ⟨0,by omega⟩ j) T (λ j=>D ⟨m-1,by omega⟩ j) Q A B C E s (by omega) w x y z v
   have hV:=Uc hm hm (λ i=>D i ⟨0,by omega⟩) R (λ i=>D i ⟨m-1,by omega⟩) S A B C E (F-s) (by omega) w x y z v
   simp only[dF,cS,uS,q2,q0]at hH hV;dsimp only[F]at hV ⊢;rw[hH,hV];congr 1;congr 1
   · exact fE λ _=>by simp only[Y,O,ne_eq]
   · exact fE λ _=>by simp only[f,P,F,ne_eq];exact⟨fun⟨a,b,c,d,e⟩=>⟨a,b,d,c,e⟩,fun⟨a,b,d,c,e⟩=>⟨a,b,c,d,e⟩⟩
 · simp only[VJ v]
open Classical in lemma Ud{α β:Type*} [Fintype α] [Fintype β] (P:α->Prop) [DecidablePred P] (f:α->β) (Q:β->Prop) [DecidablePred Q] (g:β->ℤ)
  (C:∀a,P a->Q (f a)) (F:∀b,Q b->((univ.filter λ a=>f a=b/\P a).card:ℤ)=g b):((univ.filter P).card:ℤ)=∑b∈univ.filter Q,g b:=by
 have D:(univ.filter P).card=∑b∈univ.filter Q,(univ.filter λ a=>f a=b/\P a).card:=by
  simp only[WH];rw[WC];refine HZ λ a _=>?_;by_cases A:P a
  · rw[VK A,Wd (f a)]
    · simp only[A,VR,↓reduceIte]
    · intro _ _ B;rw[VJ];exact λ h=>B h.1.symm
    · intro h;exact absurd (mf.mpr (C a A)) h
  · rw[VJ A];symm;exact WK λ _ _=>by rw[VJ];exact λ h=>A h.2
 rw[D,Vs];exact HZ λ b E=>F b (mf.mp E)
open Classical in lemma EV{m:ℕ} (hm:1<=m) (B:Fin m->Fin m->Bool) (F D E G:Fin m->Bool):
   let sMC:=By B;let s1:=List.ofFn (λ j:Fin m=>(B ⟨0,by omega⟩ j,F j))
   let s2:=List.ofFn (λ j:Fin m=>(B ⟨m-1,by omega⟩ j,D j))
   let s3:=List.ofFn (λ i:Fin m=>(B i ⟨0,by omega⟩,E i))
   let s4:=List.ofFn (λ i:Fin m=>(B i ⟨m-1,by omega⟩,G i))
   let F1 (l:Fin 26):=C4 2 (Bx l.1) (Bw l.1) s1;let F2 (l:Fin 26):=C4 2 (Bx l.1) (Bw l.1) s2;let I (l:Fin 26):=C4 2 (Bx l.1) (Bw l.1) s3;let J (l:Fin 26):=C4 2 (Bx l.1) (Bw l.1) s4
   ((univ.filter (λ g:Fin (6+m)->Fin (6+m)->Bool=>CB g=B/\DQ m hm g F D E G)).card:ℤ) =
    ∑q∈univ.filter (λ q:Fin 512×Fin 512×Fin 512×Fin 512 =>
     let (tl,tr,bl,br):=q;Fy 0 tl.1=true/\Fy 1 tr.1=true/\Fy 2 bl.1=true/\Fy 3 br.1=true /\
     (∀r c:Fin 3,(C1 tl.1 r c).toNat+(C1 br.1 r c).toNat=(C1 tr.1 r c).toNat+(C1 bl.1 r c).toNat)/\Ei tl.1 tr.1 bl.1 br.1+sMC<=4),
     DB F1 F2 I J sMC q.1.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1:=by
 dsimp only;refine Ud _ (λ g=>(B2 (DM g),B2 (DX g),B2 (DV g),B2 (Dg g))) _ _ (λ g H=>?_) (fun⟨tl,tr,bl,br⟩ ⟨h0,h1,h2,h3,hquad,C⟩=>?_)
 · have A:=(S9 hm g F D E G).mp H.2;have C:=UV hm H.2;rw[H.1]at C;exact⟨A.1.1,A.1.2.1,A.1.2.2.1,A.1.2.2.2,λ r c=>by simp only[Eu];exact A.2.1 r c,C⟩
 · refine (fE λ _=>by simp only[Um];exact⟨fun⟨⟨a,b,c,d⟩,e,f⟩=>⟨e,a,b,c,d,f⟩,fun⟨e,a,b,c,d,f⟩=>⟨⟨a,b,c,d⟩,e,f⟩⟩).trans (Fz hm B F D E G tl tr bl br ⟨h0,h1,h2,h3⟩ hquad (by dsimp only[Ei]at C;omega))
end
abbrev DG:=Fin 512×Fin 512×Fin 512×Fin 512
abbrev Ha:=Fin 512
def Ep(p a b c d:ℕ):ℕ :=
 Nat.add d (Nat.mul 512 (Nat.add c (Nat.mul 512 (Nat.add b (Nat.mul 512 (Nat.add a (Nat.mul 512 (Nat.sub 4 p))))))))
def En(q:DG):ℕ:=Ep (C6 q.1.1) q.1.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1
lemma Oq{A q2:DG} (h:En A=En q2):A=q2:=by
 rcases A with⟨⟨B,_⟩,⟨b1,_⟩,⟨c1,_⟩,⟨d1,_⟩⟩;rcases q2 with⟨⟨C,_⟩,⟨b2,_⟩,⟨c2,_⟩,⟨d2,_⟩⟩;simp only[En,Ep,Vo,Vp]at h
 have:B=C/\b1=b2/\c1=c2/\d1=d2:=by omega
 rcases this with⟨rfl,rfl,rfl,rfl⟩;rfl
def Dc(m:ℕ):ℕ:=EK m+2*EF m+4*EJ m+8*EI m+16*EY m+32*EH m+64*EN m+128*EM m+256*EL m
def Dd(m:ℕ):ℕ:=EL m+2*EM m+4*EN m+8*EH m+16*EY m+32*EI m+64*EJ m+128*EF m+256*EK m
def DS(m:ℕ):ℕ:=EJ m+2*EH m+4*EL m+8*EF m+16*EY m+32*EM m+64*EK m+128*EI m+256*EN m
lemma JX(m:ℕ):EJ m<2/\EF m<2/\EK m<2/\EH m<2/\EY m<2/\EI m<2/\EL m<2/\EM m<2/\EN m<2 :=
 ⟨Wr _ (by decide),Wr _ (by decide),Wr _ (by decide),Wr _ (by decide),Wr _ (by decide),Wr _ (by decide),Wr _ (by decide),Wr _ (by decide),Wr _ (by decide)⟩
lemma HB(m:ℕ):Dc m<512:=by have:=JX m;unfold Dc;omega
lemma HC(m:ℕ):Dd m<512:=by have:=JX m;unfold Dd;omega
lemma Gl(m:ℕ):DS m<512:=by have:=JX m;unfold DS;omega
def Eo(q:DG):DG:=(⟨Dc q.2.1.1,HB _⟩,⟨Dc q.1.1,HB _⟩,⟨Dc q.2.2.2.1,HB _⟩,⟨Dc q.2.2.1.1,HB _⟩)
def Ej(q:DG):DG:=(⟨Dd q.2.2.1.1,HC _⟩,⟨Dd q.2.2.2.1,HC _⟩,⟨Dd q.1.1,HC _⟩,⟨Dd q.2.1.1,HC _⟩)
def Ed(q:DG):DG:=(⟨DS q.1.1,Gl _⟩,⟨DS q.2.2.1.1,Gl _⟩,⟨DS q.2.1.1,Gl _⟩,⟨DS q.2.2.2.1,Gl _⟩)
def Hm(q:DG):List DG :=
 let C:=Eo q;let q2:=Ej q;let F:=Ej C;let B:=Ed q;let A:=Eo B;let D:=Ej B;let E:=Ej A
 [q,C,q2,F,B,A,D,E]
def Dk(q:DG):Finset DG:=(Hm q).toFinset
def Ev(q:DG):ℕ:=(Hm q).foldl (λ a x=>min a (En x)) (En q)
def In(q:DG):ℕ:=((Hm q).dedup).length
lemma K7(q:DG):In q=(Dk q).card:=by simp only[In,Dk];rw[<-List.toFinset_card_of_nodup (List.nodup_dedup _)];exact congrArg Finset.card (by ext x;simp)
lemma Pc(G F C E a4 D H A B:ℕ) (J:G<2) (K:F<2) (P:C<2) (L:E<2) (Q:a4<2) (O:D<2) (N:H<2) (I:A<2) (M:B<2):
 let s:=G+2*F+4*C+8*E+16*a4+32*D+64*H+128*A+256*B
 EJ s=G/\EF s=F/\EK s=C/\EH s=E/\EY s=a4/\EI s=D/\EL s=H/\EM s=A/\EN s=B:=by
 intro s;refine⟨by unfold EJ;omega,by unfold EF;omega,by unfold EK;omega,by unfold EH;omega,by unfold EY;omega,by unfold EI;omega,by unfold EL;omega,by unfold EM;omega,by unfold EN;omega⟩
lemma Pd(m:ℕ) (hm:m<512):EJ m+2*EF m+4*EK m+8*EH m+16*EY m+32*EI m+64*EL m+128*EM m+256*EN m=m:=by
 have A k:m/k=m/k%2+2*(m/(2*k)):=by rw[show 2*k=k*2 by ring,<-XE];omega
 have F:=A 1;have G:=A 2;have E:=A 4;have I:=A 8;have H:=A 16;have D:=A 32;have C:=A 64;have B:=A 128;have J:m/256=m/256%2:=(XJ (by omega)).symm
 simp only[XD,Nat.reduceMul]at F G E I H D C B;unfold EJ EF EK EH EY EI EL EM EN;linarith
lemma Jm(m:ℕ):EJ (Dc m)=EK m/\EF (Dc m)=EF m/\EK (Dc m)=EJ m/\EH (Dc m)=EI m/\EY (Dc m)=EY m/\EI (Dc m)=EH m/\EL (Dc m)=EN m/\EM (Dc m)=EM m/\EN (Dc m)=EL m:=by rcases JX m with⟨F,G,E,I,H,D,C,B,A⟩;exact Pc _ _ _ _ _ _ _ _ _ E G F D H I A B C
lemma KF(m:ℕ):EJ (Dd m)=EL m/\EF (Dd m)=EM m/\EK (Dd m)=EN m/\EH (Dd m)=EH m/\EY (Dd m)=EY m/\EI (Dd m)=EI m/\EL (Dd m)=EJ m/\EM (Dd m)=EF m/\EN (Dd m)=EK m:=by rcases JX m with⟨F,G,E,I,H,D,C,B,A⟩;exact Pc _ _ _ _ _ _ _ _ _ C B A I H D F G E
lemma Jn(m:ℕ):EJ (DS m)=EJ m/\EF (DS m)=EH m/\EK (DS m)=EL m/\EH (DS m)=EF m/\EY (DS m)=EY m/\EI (DS m)=EM m/\EL (DS m)=EK m/\EM (DS m)=EI m/\EN (DS m)=EN m:=by rcases JX m with⟨F,G,E,I,H,D,C,B,A⟩;exact Pc _ _ _ _ _ _ _ _ _ F I C G H B E D A
lemma P5(m:Ha):Dc (Dc m.1)=m.1:=by (conv_lhs=>rw[Dc]);simp only[Jm];exact Pd m.1 m.isLt
lemma P6(m:Ha):Dd (Dd m.1)=m.1:=by (conv_lhs=>rw[Dd]);simp only[KF];exact Pd m.1 m.isLt
lemma PT(m:Ha):DS (DS m.1)=m.1:=by (conv_lhs=>rw[DS]);simp only[Jn];exact Pd m.1 m.isLt
lemma PU(m:Ha):Dc (Dd m.1)=Dd (Dc m.1):=by (conv_lhs=>rw[Dc]);(conv_rhs=>rw[Dd]);simp only[Jm,KF]
lemma OS(m:Ha):DS (Dc m.1)=Dd (DS m.1):=by (conv_lhs=>rw[DS]);(conv_rhs=>rw[Dd]);simp only[Jm,Jn]
lemma OT(m:Ha):DS (Dd m.1)=Dc (DS m.1):=by (conv_lhs=>rw[DS]);(conv_rhs=>rw[Dc]);simp only[KF,Jn]
lemma KG(q:DG):Eo (Eo q)=q:=by rcases q with⟨a,b,c,d⟩;simp[Eo,P5]
lemma KH(q:DG):Ej (Ej q)=q:=by rcases q with⟨a,b,c,d⟩;simp[Ej,P6]
lemma Jo(q:DG):Ed (Ed q)=q:=by rcases q with⟨a,b,c,d⟩;simp[Ed,PT]
lemma Lh(q:DG):Eo (Ej q)=Ej (Eo q):=by rcases q with⟨a,b,c,d⟩;simp[Eo,Ej,PU]
lemma OU(q:DG):Ed (Eo q)=Ej (Ed q):=by rcases q with⟨a,b,c,d⟩;simp[Ed,Eo,Ej,OS]
lemma OV(q:DG):Ed (Ej q)=Eo (Ed q):=by rcases q with⟨a,b,c,d⟩;simp[Ed,Eo,Ej,OT]
lemma MB(q x:DG):x∈Dk q<->x=q\/x=Eo q\/x=Ej q\/x=Ej (Eo q)\/x=Ed q\/x=Eo (Ed q)\/x=Ej (Ed q)\/x=Ej (Eo (Ed q)):=by simp only[Dk,Wx,Hm,U3,U4,VO]
lemma N7{P:DG->Prop} (q:DG) (A:P q) (C:∀y,P y->P (Eo y)) (D:∀y,P y->P (Ej y)) (B:∀y,P y->P (Ed y)):∀x∈Dk q,P x:=λ x E=>by
 rw[MB]at E;rcases E with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact A
 · exact C _ A
 · exact D _ A
 · exact D _ (C _ A)
 · exact B _ A
 · exact C _ (B _ A)
 · exact D _ (B _ A)
 · exact D _ (C _ (B _ A))
lemma FZ{q x:DG} (A:x∈Dk q):Eo x∈Dk q:=by rw[MB]at A ⊢;rcases A with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp[KG,Lh]
lemma Fa{q x:DG} (A:x∈Dk q):Ej x∈Dk q:=by rw[MB]at A ⊢;rcases A with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp[KH]
lemma FO{q x:DG} (A:x∈Dk q):Ed x∈Dk q:=by rw[MB]at A ⊢;rcases A with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp[Jo,OU,OV,Lh]
lemma Dq(q:DG):q∈Dk q:=(MB q q).mpr (Or.inl rfl)
lemma F0{q x:DG} (D:x∈Dk q):Dk x=Dk q:=by
 have A:∀ {a b:DG},b∈Dk a->Dk b ⊆ Dk a:=λ E =>
  N7 _ E (λ _=>FZ) (λ _=>Fa) (λ _=>FO)
 have C:q∈Dk x:=by
  refine N7 (P:=λ y=>q∈Dk y) q (Dq q) (λ y B=>?_) (λ y B=>?_) (λ y B=>?_) x D
  · exact A (by simpa[KG] using FZ (Dq (Eo y))) B
  · exact A (by simpa[KH] using Fa (Dq (Ej y))) B
  · exact A (by simpa[Jo] using FO (Dq (Ed y))) B
 exact Finset.Subset.antisymm (A D) (A C)
lemma MC(L:List ℕ):∀a:ℕ,L.foldl min a<=a/\(∀y∈L,L.foldl min a<=y)/\(L.foldl min a=a\/L.foldl min a∈L):=by
 induction L with
 | nil=>intro a;exact⟨VM _,by simp,Or.inl rfl⟩
 | cons x xs ih =>
  intro a;have h:=ih (min a x);refine⟨Wh h.1 (min_le_left _ _),λ y A=>?_,?_⟩
  · rcases List.mem_cons.mp A with rfl|hy';exact Wh h.1 (min_le_right _ _);exact h.2.1 y hy'
  · rcases h.2.2 with e|hm
    · rcases min_choice a x with h1|h1;exact Or.inl (e.trans h1);exact Or.inr (List.mem_cons.mpr (Or.inl (e.trans h1)))
    · exact Or.inr (Ut _ hm)
lemma Gv{q x:DG} (A:x∈Dk q):Ev q<=En x:=by simpa only[Ev,List.foldl_map] using (MC ((Hm q).map En) (En q)).2.1 (En x) (List.mem_map_of_mem (by simpa[Dk] using A))
lemma Hb(q:DG):∃r∈Dk q,En r=Ev q:=by have h:=(MC ((Hm q).map En) (En q)).2.2;rw[List.foldl_map]at h;rcases h with e|hm;exact⟨q,Dq q,e.symm⟩;rcases List.mem_map.mp hm with⟨r,A,B⟩;exact⟨r,by simpa[Dk] using A,B⟩
lemma MD{q x:DG} (A:x∈Dk q):Ev x=Ev q:=by
 have B:Ev q<=Ev x:=by obtain⟨r,hr,hk⟩:=Hb x;rw[<-hk];exact Gv (F0 A ▸ hr)
 have C:Ev x<=Ev q:=by obtain⟨r,hr,hk⟩:=Hb q;rw[<-hk];exact Gv ((F0 A).symm ▸ hr)
 exact le_antisymm C B
lemma KI{A q2:DG} (B:A≠q2) (C:Ev A=En A) (D:Ev q2=En q2):Disjoint (Dk A) (Dk q2):=by rw[Finset.disjoint_left];intro x F E;have e:=(F0 F).symm.trans (F0 E);exact B (Oq (le_antisymm (by rw[<-C];exact Gv (e.symm ▸ Dq q2)) (by rw[<-D];exact Gv (e ▸ Dq A))))
open Classical in
noncomputable def ET(s:ℕ):Finset DG :=
 (@Finset.univ DG (Fintype.ofFinite DG)).filter λ q =>
  let (tl,tr,bl,br):=q
  Fy 0 tl.1=true/\Fy 1 tr.1=true/\Fy 2 bl.1=true/\Fy 3 br.1=true /\
  (∀r c:Fin 3,(C1 tl.1 r c).toNat+(C1 br.1 r c).toNat=(C1 tr.1 r c).toNat+(C1 bl.1 r c).toNat) /\
  Ei tl.1 tr.1 bl.1 br.1+s<=4
lemma GI{s:ℕ} {q:DG} (A:∀r c:Fin 3,(C1 q.1.1 r c).toNat+(C1 q.2.2.2.1 r c).toNat=(C1 q.2.1.1 r c).toNat+(C1 q.2.2.1.1 r c).toNat) (F:Ei q.1.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1+s<=4): C6 q.1.1<=4-s/\C6 q.2.1.1<=4-s/\C6 q.2.2.1.1<=4-s/\C6 q.2.2.2.1<=4-s:=by
 have H:∀O N M J K I G D c2 L d1 d2:ℕ,J+K+I<=G+D+c2+(max O (L+J-G)+max N (d1+K-D)+max M (d2+I-c2)):=by intros;omega
 have C m:C6 m=Cw m 0+Cw m 1+Cw m 2:=by simp[C6,Cw];ring
 have E m:C6 m=CT m 0+CT m 1+CT m 2:=by simp[C6,CT];ring
 have R:C6 q.2.2.1.1<=C6 q.1.1+Kj q.1.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1:=by rw[C,C];exact H _ _ _ _ _ _ _ _ _ _ _ _
 have P:C6 q.2.1.1<=C6 q.1.1+Kk q.1.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1:=by rw[E,E];exact H _ _ _ _ _ _ _ _ _ _ _ _
 have Q:C6 q.1.1+C6 q.2.2.2.1=C6 q.2.1.1+C6 q.2.2.1.1:=by
  have B m:C6 m = ∑r:Fin 3,∑c:Fin 3,(C1 m r c).toNat:=by have h:=Dh m;simp only[C6,Uk,h];ring
  rw[B,B,B,B,<-V6,<-V6];exact V3 rfl λ r _=>by rw[<-V6,<-V6];exact V3 rfl λ c _=>A r c
 unfold Ei at F;omega
structure CMeta where
 m:Ha
 (pop r0 r1 r2 c0 c1 c2:ℕ)
 (h0 h1 h2 v0 v1 v2:Bool)
 (fh fv fhv tr tfh tfv tfhv:ℕ)
abbrev IX:=List CMeta
def JY(D H B A F G I E C:ℕ):ℕ :=
 Nat.add D (Nat.add (Nat.mul 2 H) (Nat.add (Nat.mul 4 B) (Nat.add (Nat.mul 8 A)
  (Nat.add (Nat.mul 16 F) (Nat.add (Nat.mul 32 G) (Nat.add (Nat.mul 64 I) (Nat.add (Nat.mul 128 E) (Nat.mul 256 C))))))))
def SD(J m:ℕ):Bool :=
 let e:=Nat.beq;let H:=Nat.mod m 2;let A:=Nat.mod (Nat.div m 2) 2;let G:=Nat.mod (Nat.div m 4) 2;let D:=Nat.mod (Nat.div m 8) 2;let a4:=Nat.mod (Nat.div m 16) 2;let C:=Nat.mod (Nat.div m 32) 2;let I:=Nat.mod (Nat.div m 64) 2;let B:=Nat.mod (Nat.div m 128) 2;let F:=Nat.mod (Nat.div m 256) 2;let E:=e a4 A||e a4 D||e a4 C||e a4 B
 match J with
 | 0=>(e H A||e H D)&&(e A H||e A G||e A a4)&&(e D H||e D a4||e D I)&&E
 | 1=>(e G A||e G C)&&(e A H||e A G||e A a4)&&(e C G||e C a4||e C F)&&E
 | 2=>(e I D||e I B)&&(e B I||e B F||e B a4)&&(e D H||e D a4||e D I)&&E
 | _=>(e F C||e F B)&&(e B I||e B F||e B a4)&&(e C G||e C a4||e C F)&&E
def DE(t:ℕ) (m:Ha):CMeta :=
 let v:=m.1;let e:=Nat.beq;let G:=Nat.mod v 2;let A:=Nat.mod (Nat.div v 2) 2;let F:=Nat.mod (Nat.div v 4) 2;let D:=Nat.mod (Nat.div v 8) 2;let a4:=Nat.mod (Nat.div v 16) 2;let C:=Nat.mod (Nat.div v 32) 2;let H:=Nat.mod (Nat.div v 64) 2;let B:=Nat.mod (Nat.div v 128) 2;let E:=Nat.mod (Nat.div v 256) 2;let I:=Nat.add (Nat.add G A) F;let K:=Nat.add (Nat.add D a4) C;let J:=Nat.add (Nat.add H B) E;let M:=Nat.add (Nat.add G D) H;let L:=Nat.add (Nat.add A a4) B;let c2:=Nat.add (Nat.add F C) E
 let (h0,h1,h2,v0,v1,v2):=match t with
  | 0=>(!(e F A||e F C)&&e F 1,!(e C F||e C a4||e C E)&&e C 1,false,!(e H D||e H B)&&e H 1,!(e B H||e B a4||e B E)&&e B 1,false)
  | 1=>(!(e G A||e G D)&&e G 1,!(e D G||e D a4||e D H)&&e D 1,false,false,!(e B H||e B a4||e B E)&&e B 1,!(e E C||e E B)&&e E 1)
  | 2=>(false,!(e C F||e C a4||e C E)&&e C 1,!(e E C||e E B)&&e E 1,!(e G A||e G D)&&e G 1,!(e A G||e A F||e A a4)&&e A 1,false)
  | _=>(false,!(e D G||e D a4||e D H)&&e D 1,!(e H D||e H B)&&e H 1,false,!(e A G||e A F||e A a4)&&e A 1,!(e F A||e F C)&&e F 1)
 ⟨m,Nat.add (Nat.add I K) J,I,K,J,M,L,c2,h0,h1,h2,v0,v1,v2,
  JY F A G C a4 D E B H,JY H B E D a4 C G A F,JY E B H C a4 D F A G,
  JY G D H A a4 B F C E,JY H D G B a4 A E C F,JY F C E A a4 B G D H,JY E C F B a4 A H D G⟩
def JZ(v:ℕ):Ha:=⟨Nat.mod v 512,Wr v (by decide)⟩
def Ff(L:IX):ℕ:=L.foldl (λ a c=>Nat.lor a (Nat.pow 2 c.m.1)) 0
def IY(A m:ℕ):Bool:=Nat.beq (Nat.mod (Nat.div A (Nat.pow 2 m)) 2) 1
def Dz(A:ℕ):IX :=
 let rec go:(n:ℕ)->n<=512->IX->IX
  | 0,_,a=>a
  | n+1,h,a=>go n (Wn h) (match SD A n with
   | true=>let c:=DE A ⟨n,h⟩;match Nat.ble c.pop 4 with | true=>c::a | false=>a
   | false=>a)
 go 512 (Nat.le_refl 512) []
def GW(b:Bool):ℕ:=match b with | true=>1 | false=>0
def Fn(a b:ℕ):ℕ:=match Nat.ble a b with | true=>b | false=>a
def HM(a b:Bool):Bool:=match a with | true=>true | false=>b
def FK(A B C D:CMeta):ℕ :=
 let r0:=Fn (GW (HM A.h0 B.h0)) (Nat.sub (Nat.add (GW (HM C.h0 D.h0)) C.r0) A.r0);let r1:=Fn (GW (HM A.h1 B.h1)) (Nat.sub (Nat.add (GW (HM C.h1 D.h1)) C.r1) A.r1);let r2:=Fn (GW (HM A.h2 B.h2)) (Nat.sub (Nat.add (GW (HM C.h2 D.h2)) C.r2) A.r2);let c0:=Fn (GW (HM A.v0 C.v0)) (Nat.sub (Nat.add (GW (HM B.v0 D.v0)) B.c0) A.c0);let c1:=Fn (GW (HM A.v1 C.v1)) (Nat.sub (Nat.add (GW (HM B.v1 D.v1)) B.c1) A.c1);let c2:=Fn (GW (HM A.v2 C.v2)) (Nat.sub (Nat.add (GW (HM B.v2 D.v2)) B.c2) A.c2)
 Nat.add (Nat.add A.pop (Nat.add (Nat.add r0 r1) r2)) (Nat.add (Nat.add c0 c1) c2)
def J6(A B:CMeta):ℕ :=
 let C:=Nat.add (Nat.add (GW (HM A.h0 B.h0)) (GW (HM A.h1 B.h1))) (GW (HM A.h2 B.h2));let c0:=Fn (GW A.v0) (Nat.sub (Nat.add (GW B.v0) B.c0) A.c0);let c1:=Fn (GW A.v1) (Nat.sub (Nat.add (GW B.v1) B.c1) A.c1);let c2:=Fn (GW A.v2) (Nat.sub (Nat.add (GW B.v2) B.c2) A.c2)
 Nat.add (Nat.add A.pop C) (Nat.add (Nat.add c0 c1) c2)
def J7(A B:CMeta):ℕ :=
 let r0:=Fn (GW A.h0) (Nat.sub (Nat.add (GW B.h0) B.r0) A.r0);let r1:=Fn (GW A.h1) (Nat.sub (Nat.add (GW B.h1) B.r1) A.r1);let r2:=Fn (GW A.h2) (Nat.sub (Nat.add (GW B.h2) B.r2) A.r2);let C:=Nat.add (Nat.add (GW (HM A.v0 B.v0)) (GW (HM A.v1 B.v1))) (GW (HM A.v2 B.v2))
 Nat.add (Nat.add A.pop (Nat.add (Nat.add r0 r1) r2)) C
def HD(B tr A C:CMeta):Bool :=
 let D:=Ep B.pop B.m.1 tr.m.1 A.m.1 C.m.1
 Nat.ble D (Ep tr.pop tr.fh B.fh C.fh A.fh)&&Nat.ble D (Ep A.pop A.fv C.fv B.fv tr.fv) &&
 Nat.ble D (Ep C.pop C.fhv A.fhv tr.fhv B.fhv)&&Nat.ble D (Ep B.pop B.tr A.tr tr.tr C.tr) &&
 Nat.ble D (Ep A.pop A.tfh B.tfh C.tfh tr.tfh)&&Nat.ble D (Ep tr.pop tr.tfv C.tfv B.tfv A.tfv) &&
 Nat.ble D (Ep C.pop C.tfhv tr.tfhv A.tfhv B.tfhv)
def H0(x:ℕ):List ℕ->Bool | []=>false | y::ys=>match Nat.beq x y with | true=>true | false=>H0 x ys
def Gz:List ℕ->ℕ | []=>0 | x::xs=>match H0 x xs with | true=>Gz xs | false=>Nat.add 1 (Gz xs)
def IU(B tr A C:CMeta):ℕ :=
 Gz [Ep B.pop B.m.1 tr.m.1 A.m.1 C.m.1,Ep tr.pop tr.fh B.fh C.fh A.fh,
  Ep A.pop A.fv C.fv B.fv tr.fv,Ep C.pop C.fhv A.fhv tr.fhv B.fhv,
  Ep B.pop B.tr A.tr tr.tr C.tr,Ep A.pop A.tfh B.tfh C.tfh tr.tfh,
  Ep tr.pop tr.tfv C.tfv B.tfv A.tfv,Ep C.pop C.tfhv tr.tfhv A.tfhv B.tfhv]
def OW(B J:ℕ) (H I:CMeta) (E D A F:ℕ):IX->List DG->List DG
 | [],a=>a
 | bl::bls,a =>
  let G:=bl.m.1
  let L:=match Nat.beq (Nat.land G A) F with
   | false=>a
   | true=>let C:=Nat.sub (Nat.add D G) E
    match IY J C with
    | false=>a
    | true=>let K:=DE 3 (JZ C);match Nat.ble (FK H I bl K) B with | true=>(H.m,I.m,bl.m,K.m)::a | false=>a
  OW B J H I E D A F bls L
def Mu(B E:ℕ) (D:CMeta) (A:ℕ) (C:IX):IX->List DG->List DG
 | [],a=>a
 | tr::trs,a=>let d:=Nat.xor A tr.m.1;Mu B E D A C trs (OW B E D tr A tr.m.1 d (Nat.land A d) C a)
def Jp(s:ℕ):List DG :=
 match Nat.ble s 4 with
 | false=>[]
 | true =>
  let B:=Nat.sub 4 s;let E:=(Dz 0).filter λ c=>Nat.ble c.pop B;let D:=(Dz 1).filter λ c=>Nat.ble c.pop B;let c2:=(Dz 2).filter λ c=>Nat.ble c.pop B;let G:=Ff ((Dz 3).filter λ c=>Nat.ble c.pop B)
  E.foldl (λ a A=>Mu B G A A.m.1 (c2.filter λ F=>Nat.ble (J7 A F) B) (D.filter λ C=>Nat.ble (J6 A C) B) a) []
def ME(J:ℕ) (A B:CMeta) (G F C H:ℕ):IX->List (DG×ℕ)->List (DG×ℕ)
 | [],a=>a
 | bl::bls,a =>
  let I:=bl.m.1
  let K:=match Nat.beq (Nat.land I C) H with
   | false=>a
   | true=>let E:=Nat.sub (Nat.add F I) G
    match IY J E with
    | false=>a
    | true=>let D:=DE 3 (JZ E);match Nat.ble (FK A B bl D) 4 with
     | false=>a
     | true=>match HD A B bl D with | true=>((A.m,B.m,bl.m,D.m),IU A B bl D)::a | false=>a
  ME J A B G F C H bls K
def Kl(D:ℕ) (C:CMeta) (A:ℕ) (B:IX):IX->List (DG×ℕ)->List (DG×ℕ)
 | [],a=>a
 | tr::trs,a=>let d:=Nat.xor A tr.m.1;Kl D C A B trs (ME D C tr A tr.m.1 d (Nat.land A d) B a)
def FI:List (DG×ℕ):=
 let D:=(Dz 0).filter λ c=>Nat.ble c.m.1 c.tr;let C:=Dz 1;let c2:=Dz 2;let E:=Ff (Dz 3)
 D.foldl (λ a A=>let p:=A.pop
  Kl E A A.m.1 (c2.filter λ B=>Nat.ble B.pop p&&Nat.ble (J7 A B) 4)
   (C.filter λ tr=>Nat.ble tr.pop p&&Nat.ble (J6 A tr) 4) a) []
lemma Q1(A:Fin 4) (m:ℕ):SD A.1 m=Fy A.1 m:=by fin_cases A<;>rfl
structure CSpec (cid:ℕ) (m:Ha) (c:CMeta):Prop where
 hm:c.m=m
 hp:c.pop=C6 m.1
 r0:c.r0=Cw m.1 0
 r1:c.r1=Cw m.1 1
 r2:c.r2=Cw m.1 2
 c0:c.c0=CT m.1 0
 c1:c.c1=CT m.1 1
 c2:c.c2=CT m.1 2
 h0:c.h0=BW (Dm cid m.1&&&Dl cid m.1) 0
 h1:c.h1=BW (Dm cid m.1&&&Dl cid m.1) 1
 h2:c.h2=BW (Dm cid m.1&&&Dl cid m.1) 2
 v0:c.v0=BW (D2 cid m.1&&&Dv cid m.1) 0
 v1:c.v1=BW (D2 cid m.1&&&Dv cid m.1) 1
 v2:c.v2=BW (D2 cid m.1&&&Dv cid m.1) 2
 f0:c.fh=Dc m.1
 f1:c.fv=Dd m.1
 f2:c.fhv=Dd (Dc m.1)
 f3:c.tr=DS m.1
 f4:c.tfh=Dc (DS m.1)
 f5:c.tfv=Dd (DS m.1)
 f6:c.tfhv=Dd (Dc (DS m.1))
lemma EZ(A:ℕ) (R:A<4) (m:Ha):CSpec A m (DE A m):=by
 rcases JX m.1 with⟨L,Q,J,N,S,P,I,M,K⟩;have O a b:Nat.div a b=a/b:=rfl;have hm a b:Nat.mod a b=a%b:=rfl
 have h1:∀(H F G:Fin 2) (p0 p1 p2:Bool),
  BW ((if p0 then 0 else 1)+(if p1 then 0 else 2)&&&(H.1+2*F.1+4*G.1)) 0=(!p0&&Nat.beq H.1 1) /\
  BW ((if p0 then 0 else 1)+(if p1 then 0 else 2)&&&(H.1+2*F.1+4*G.1)) 1=(!p1&&Nat.beq F.1 1) /\
  BW ((if p0 then 0 else 1)+(if p1 then 0 else 2)&&&(H.1+2*F.1+4*G.1)) 2=false /\
  BW ((if p1 then 0 else 2)+(if p2 then 0 else 4)&&&(H.1+2*F.1+4*G.1)) 0=false /\
  BW ((if p1 then 0 else 2)+(if p2 then 0 else 4)&&&(H.1+2*F.1+4*G.1)) 1=(!p1&&Nat.beq F.1 1) /\
  BW ((if p1 then 0 else 2)+(if p2 then 0 else 4)&&&(H.1+2*F.1+4*G.1)) 2=(!p2&&Nat.beq G.1 1):=by decide
 let c:=DE A m;let e:=Nat.beq;let v:=m.1
 have E:c.h0=BW (Dm A v&&&Dl A v) 0/\c.h1=BW (Dm A v&&&Dl A v) 1/\c.h2=BW (Dm A v&&&Dl A v) 2 /\
  c.v0=BW (D2 A v&&&Dv A v) 0/\c.v1=BW (D2 A v&&&Dv A v) 1/\c.v2=BW (D2 A v&&&Dv A v) 2:=by
  dsimp only[c];interval_cases A
  · have B:=h1 ⟨_,J⟩ ⟨_,P⟩ ⟨_,K⟩ (e (EK v) (EF v)||e (EK v) (EI v)) (e (EI v) (EK v)||e (EI v) (EY v)||e (EI v) (EN v)) false;have C:=h1 ⟨_,I⟩ ⟨_,M⟩ ⟨_,K⟩ (e (EL v) (EH v)||e (EL v) (EM v)) (e (EM v) (EL v)||e (EM v) (EY v)||e (EM v) (EN v)) false;exact⟨B.1.symm,B.2.1.symm,B.2.2.1.symm,C.1.symm,C.2.1.symm,C.2.2.1.symm⟩
  · have B:=h1 ⟨_,L⟩ ⟨_,N⟩ ⟨_,I⟩ (e (EJ v) (EF v)||e (EJ v) (EH v)) (e (EH v) (EJ v)||e (EH v) (EY v)||e (EH v) (EL v)) false;have C:=h1 ⟨_,I⟩ ⟨_,M⟩ ⟨_,K⟩ false (e (EM v) (EL v)||e (EM v) (EY v)||e (EM v) (EN v)) (e (EN v) (EI v)||e (EN v) (EM v));exact⟨B.1.symm,B.2.1.symm,B.2.2.1.symm,C.2.2.2.1.symm,C.2.2.2.2.1.symm,C.2.2.2.2.2.symm⟩
  · have B:=h1 ⟨_,J⟩ ⟨_,P⟩ ⟨_,K⟩ false (e (EI v) (EK v)||e (EI v) (EY v)||e (EI v) (EN v)) (e (EN v) (EI v)||e (EN v) (EM v));have C:=h1 ⟨_,L⟩ ⟨_,Q⟩ ⟨_,J⟩ (e (EJ v) (EF v)||e (EJ v) (EH v)) (e (EF v) (EJ v)||e (EF v) (EK v)||e (EF v) (EY v)) false;exact⟨B.2.2.2.1.symm,B.2.2.2.2.1.symm,B.2.2.2.2.2.symm,C.1.symm,C.2.1.symm,C.2.2.1.symm⟩
  · have B:=h1 ⟨_,L⟩ ⟨_,N⟩ ⟨_,I⟩ false (e (EH v) (EJ v)||e (EH v) (EY v)||e (EH v) (EL v)) (e (EL v) (EH v)||e (EL v) (EM v));have C:=h1 ⟨_,L⟩ ⟨_,Q⟩ ⟨_,J⟩ false (e (EF v) (EJ v)||e (EF v) (EK v)||e (EF v) (EY v)) (e (EK v) (EF v)||e (EK v) (EI v));exact⟨B.2.2.2.1.symm,B.2.2.2.2.1.symm,B.2.2.2.2.2.symm,C.2.2.2.1.symm,C.2.2.2.2.1.symm,C.2.2.2.2.2.symm⟩
 have D:c.fh=Dc v/\c.fv=Dd v/\c.fhv=Dd (Dc v)/\c.tr=DS v/\c.tfh=Dc (DS v)/\c.tfv=Dd (DS v)/\c.tfhv=Dd (Dc (DS v)):=by
  refine⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals (first | (conv_rhs=>rw[Dd];simp only[Jm,Jn]) | (conv_rhs=>rw[Dc];simp only[Jn]) | skip)
  all_goals (dsimp only[c,v,DE];simp only[JY,Dc,Dd,DS,EJ,EF,EK,EH,EY,EI,EL,EM,EN,O,hm,Vo,Vp];ring)
 refine⟨rfl,?_,?_,?_,?_,?_,?_,?_,E.1,E.2.1,E.2.2.1,E.2.2.2.1,E.2.2.2.2.1,E.2.2.2.2.2,D.1,D.2.1,D.2.2.1,D.2.2.2.1,D.2.2.2.2.1,D.2.2.2.2.2.1,D.2.2.2.2.2.2⟩ <;>
  (dsimp only[DE];simp only[C6,Cw,CT,EJ,EF,EK,EH,EY,EI,EL,EM,EN,O,hm,Vo];try ring)
lemma FC(A:ℕ) (E:A<4): ((Dz A).map (·.m)).Nodup/\(∀c∈Dz A,c=DE A c.m/\Fy A c.m.1=true/\C6 c.m.1<=4) /\ (∀m:Ha,Fy A m.1=true->C6 m.1<=4->DE A m∈Dz A):=by
 let O (c:CMeta):=c=DE A c.m/\Fy A c.m.1=true/\C6 c.m.1<=4
 have P:∀(n:ℕ) (B:n<=512) (a:IX),(a.map (·.m)).Nodup->(∀c∈a,n<=c.m.1)->(∀c∈a,O c) ->
  let r:=Dz.go A n B a
  (r.map (·.m)).Nodup/\(∀c∈r,O c)/\(∀m:Ha,m.1<n->Fy A m.1=true->C6 m.1<=4->DE A m∈r)/\(∀c∈a,c∈r):=by
  intro n;induction n with
  | zero=>intro _ a G _ F;exact⟨G,F,λ _ hm=>by omega,λ _ C=>C⟩
  | succ k ih =>
   intro B a G J F;dsimp only[Dz.go]
   have M (hb:Fy A k=true->¬C6 k<=4):
    let r:=Dz.go A k (Wn B) a
    (r.map (·.m)).Nodup/\(∀c∈r,O c)/\(∀m:Ha,m.1<k+1->Fy A m.1=true->C6 m.1<=4->DE A m∈r)/\(∀c∈a,c∈r):=by
    have i:=ih (Wn B) a G (λ c C=>by have:=J c C;omega) F
    exact⟨i.1,i.2.1,λ m hm K hp=>if hmk:m.1=k then absurd (hmk ▸ hp) (hb (hmk ▸ K)) else i.2.2.1 m (by omega) K hp,i.2.2.2⟩
   cases L:SD A k
   · exact M λ h _=>by rw[<-Q1 ⟨A,E⟩ k,L]at h;exact Bool.noConfusion h
   · set H:=DE A ⟨k,B⟩;have N:=EZ A E ⟨k,B⟩;cases I:Nat.ble H.pop 4
     · exact M λ _ hp=>by have:Nat.ble H.pop 4=true:=Nat.ble_eq.mpr (N.hp ▸ hp);rw[I]at this;exact Bool.noConfusion this
     · have D:H.m=⟨k,B⟩:=N.hm
       have i:=ih (Wn B) (H::a)
        (List.nodup_cons.mpr ⟨λ hm=>by rcases List.mem_map.mp hm with⟨y,R,Q⟩;have:=J y R;have:y.m.1=k:=congrArg Fin.val (Q.trans D);omega,G⟩)
        (λ c C=>by rcases List.mem_cons.mp C with rfl|hc';rw[D];have:=J c hc';omega)
        (λ c C=>by rcases List.mem_cons.mp C with rfl|hc';exact⟨by rw[D],by rw[D,<-Q1 ⟨A,E⟩ k];exact L,by rw[D,<-N.hp];exact Nat.ble_eq.mp I⟩;exact F c hc')
       exact⟨i.1,i.2.1,λ m hm K hp=>if hmk:m.1=k then by rw[show m=⟨k,B⟩ from Uf hmk];exact i.2.2.2 H Uu else i.2.2.1 m (by omega) K hp,λ c C=>i.2.2.2 c (Ut _ C)⟩
 have h:=P 512 (VM 512) [] List.nodup_nil (by simp) (by simp);exact⟨h.1,h.2.1,λ m=>h.2.2.1 m m.isLt⟩
lemma P7 b:GW b=if b=true then 1 else 0:=by cases b<;>rfl
lemma OX a b:Fn a b=max a b:=by
 unfold Fn;cases h:Nat.ble a b<;>dsimp only
 · exact (max_eq_left (by have:¬a<=b:=(by rw[<-Wp];simp[h]);omega)).symm
 · exact (max_eq_right (Nat.ble_eq.mp h)).symm
lemma OY a b:HM a b=(a||b):=by cases a<;>rfl
lemma H1(B C D E:Ha):FK (DE 0 B) (DE 1 C) (DE 2 D) (DE 3 E)=Ei B.1 C.1 D.1 E.1:=by
 have A:=EZ 0 (by omega) B;have s1:=EZ 1 (by omega) C;have s2:=EZ 2 (by omega) D;have s3:=EZ 3 (by omega) E
 simp only[FK,Ei,Kj,Kk,P7,OX,OY,Vo,Vn,A.hp,A.r0,A.r1,A.r2,A.c0,A.c1,A.c2,A.h0,A.h1,A.h2,A.v0,A.v1,A.v2,s1.c0,s1.c1,s1.c2,s1.h0,s1.h1,s1.h2,s1.v0,s1.v1,s1.v2,s2.r0,s2.r1,s2.r2,s2.h0,s2.h1,s2.h2,s2.v0,s2.v1,s2.v2,s3.h0,s3.h1,s3.h2,s3.v0,s3.v1,s3.v2]
lemma Os(p:ℕ) (T P I R U Q O M c2 H d1 d2 F D B A C E:Bool) (V X u2 G K N J L S:ℕ):
 let f (z:Bool):=if z=true then 1 else 0
 (p+(f (T||R)+f (P||U)+f (I||Q)))+(max (f O) (f H+G-J)+max (f M) (f d1+K-L)+max (f c2) (f d2+N-S)) <=
 (p+(max (f (T||R)) V+max (f (P||U)) X+max (f (I||Q)) u2))+(max (f (O||F)) (f (H||A)+G-J)+max (f (M||D)) (f (d1||C)+K-L)+max (f (c2||B)) (f (d2||E)+N-S)):=by
 have h:∀w z:Bool,(if w=true then 1 else 0)<=(if (w||z)=true then 1 else 0):=by decide
 have hm:∀Z Y a W x y:ℕ,Z<=Y->a<=W->max Z (a+x-y)<=max Y (W+x-y):=by intros;omega
 have:=hm _ _ _ _ G J (h O F) (h H A);have:=hm _ _ _ _ K L (h M D) (h d1 C);have:=hm _ _ _ _ N S (h c2 B) (h d2 E)
 have:=le_max_left (if (T||R)=true then 1 else 0) V;have:=le_max_left (if (P||U)=true then 1 else 0) X;have:=le_max_left (if (I||Q)=true then 1 else 0) u2
 dsimp only;linarith
lemma N8(C D A B:CMeta):J6 C D<=FK C D A B:=by unfold J6 FK;simp only[P7,OX,OY,Vo,Vn];exact Os C.pop _ _ _ _ _ _ _ _ _ _ _ _ A.v0 A.v1 A.v2 B.v0 B.v1 B.v2 _ _ _ _ _ _ _ _ _
lemma N9(A C B D:CMeta):J7 A B<=FK A C B D:=by
 unfold J7 FK;simp only[P7,OX,OY,Vo,Vn]
 have h:=Os A.pop A.v0 A.v1 A.v2 B.v0 B.v1 B.v2 A.h0 A.h1 A.h2 B.h0 B.h1 B.h2 C.h0 C.h1 C.h2 D.h0 D.h1 D.h2
  ((if (C.v0||D.v0)=true then 1 else 0)+C.c0-A.c0) ((if (C.v1||D.v1)=true then 1 else 0)+C.c1-A.c1) ((if (C.v2||D.v2)=true then 1 else 0)+C.c2-A.c2)
  B.r0 B.r1 B.r2 A.r0 A.r1 A.r2;dsimp only at h;linarith
lemma NF(L:IX) (m:ℕ):IY (Ff L) m=true<->∃c∈L,c.m.1=m:=by
 have A a:IY a m=a.testBit m:=by rw[XU,XX];simp only[IY,XA,decide_eq_true_iff];rfl
 rw[A];have h:∀(L:IX) (a:ℕ),(L.foldl (λ a x=>Nat.lor a (Nat.pow 2 x.m.1)) a).testBit m=true<->a.testBit m=true\/∃c∈L,c.m.1=m:=by
  intro L;induction L with
  | nil=>intro a;simp
  | cons x xs ih =>
   intro a;simp only[Ux,ih,U3,exists_eq_or_imp]
   have B:(Nat.lor a (Nat.pow 2 x.m.1)).testBit m=true<->a.testBit m=true\/x.m.1=m:=by change (a|||2^x.m.1).testBit m=true<->_;rw[Nat.testBit_or,Vj,Nat.testBit_two_pow,decide_eq_true_eq]
   rw[B];tauto
 simpa[Ff,XV] using h L 0
lemma Io(A B C D:ℕ) (V:A<512) (L:B<512) (R:C<512) (s:D<512): (∀r c:Fin 3,(C1 A r c).toNat+(C1 D r c).toNat=(C1 B r c).toNat+(C1 C r c).toNat) <-> (Nat.land C (Nat.xor A B)=Nat.land A (Nat.xor A B)/\D=Nat.sub (Nat.add B C) A):=by
 let t (m k:ℕ):=(m.testBit k).toNat;have I (m k:ℕ):m.testBit k=(m/2^k%2==1):=by rw[XU,XX];simp
 have K (m:ℕ) (hm:m<512) (k:ℕ) (G:k>=9):m.testBit k=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Wh (by decide:512<=2^9) (Nat.pow_le_pow_right (by omega) G)))
 have N:∀a b c:Bool,((c&&(a^^b))=(a&&(a^^b)))<->(a.toNat<=b.toNat+c.toNat/\b.toNat+c.toNat<=a.toNat+1):=by decide
 have o:Nat.land C (Nat.xor A B)=Nat.land A (Nat.xor A B)<->∀k<9,t A k<=t B k+t C k/\t B k+t C k<=t A k+1:=by
  change (C&&&(A^^^B))=(A&&&(A^^^B))<->_;rw[Nat.eq_iff_testBit_eq];constructor
  · intro h k G;have:=h k;simp only[Wu,W3]at this;exact (N _ _ _).mp this
  · intro h k;simp only[Wu,W3];by_cases G:k<9;exact (N _ _ _).mpr (h k G);rw[K A V k (by omega),K B L k (by omega),K C R k (by omega)]
 have g:(∀r c:Fin 3,(C1 A r c).toNat+(C1 D r c).toNat=(C1 B r c).toNat+(C1 C r c).toNat)<->∀k<9,t A k+t D k=t B k+t C k :=
  ⟨λ h k G=>by have:=h ⟨k/3,by omega⟩ ⟨k%3,by omega⟩;simp only[C1,show 3*(k/3)+k%3=k by omega,<-I]at this;exact this,
   λ h r c=>by have:=h (3*r.1+c.1) (by omega);simp only[C1,<-I];exact this⟩
 have E (m:ℕ) (hm:m<512): ∑k:Fin 9,2^k.1*t m k.1=m:=by have H:=Dh m;simp only[C1,Uh,Ui,Uj,Nat.reduceMul,Nat.reduceAdd,<-I]at H;rcases H with⟨q0,X,q2,P,T,S,O,U,W⟩;have f:=Pd m hm;rw[q0,X,q2,P,T,S,O,U,W]at f;simp[Fin.sum_univ_succ,t]at f ⊢;linarith
 rw[g,o];constructor
 · intro h;refine⟨λ k G=>by have:=h k G;dsimp only[t]at this ⊢;cases H:D.testBit k<;>simp only[H,XL,XB]at this<;>omega,?_⟩
   have Y:D+A=B+C:=by rw[<-E D s,<-E A V,<-E B L,<-E C R,<-V6,<-V6];exact V3 rfl λ k _=>by rw[<-Wg,<-Wg,Vu (t D k.1),h k.1 k.isLt]
   exact Nat.eq_sub_of_add_eq Y
 · rintro⟨J,e⟩;let d k:=t B k+t C k-t A k
   have F k (G:k<9):d k<2:=by have:=J k G;dsimp only[d];omega
   have Z:(∑k:Fin 9,2^k.1*d k.1)+A=B+C:=by rw[<-E A V,<-E B L,<-E C R,<-V6,<-V6];exact V3 rfl λ k _=>by rw[<-Wg,<-Wg,Wm (J k.1 k.isLt).1]
   have Q:D=d 0+2*d 1+4*d 2+8*d 3+16*d 4+32*d 5+64*d 6+128*d 7+256*d 8:=by
    have L:D = ∑k:Fin 9,2^k.1*d k.1:=e.trans (by change B+C-A=_;rw[<-Z,Vx])
    rw[L];simp[Fin.sum_univ_succ];ring
   have M:=Pc (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7) (d 8) (F 0 (by omega)) (F 1 (by omega)) (F 2 (by omega)) (F 3 (by omega)) (F 4 (by omega)) (F 5 (by omega)) (F 6 (by omega)) (F 7 (by omega)) (F 8 (by omega))
   dsimp only at M;rw[<-Q]at M;rcases M with⟨l,n,i,p,v,q,u,j,w⟩;have H:=Dh D;simp only[C1,Uh,Ui,Uj,Nat.reduceMul,Nat.reduceAdd,<-I]at H;rcases H with⟨q0,X,q2,P,T,S,O,U,W⟩;intro k G;dsimp only[t];interval_cases k<;>simp only[<-q0,<-X,<-q2,<-P,<-T,<-S,<-O,<-U,<-W,l,n,i,p,v,q,u,j,w,d,t]<;>exact Nat.add_sub_of_le (J _ (by omega)).1
lemma Ja(L:IX) (p:CMeta->Bool) (A:(L.map (·.m)).Nodup):((L.filter p).map (·.m)).Nodup:=by
 induction L with
 | nil=>simp
 | cons a as ih =>
  simp only[Uq,List.nodup_cons]at A;simp only[W1];split_ifs
  · exact List.nodup_cons.mpr ⟨λ hm=>A.1 (by rcases List.mem_map.mp hm with⟨x,B,e⟩;exact List.mem_map.mpr ⟨x,Ur B,e⟩),ih A.2⟩
  · exact ih A.2
lemma OZ{α β γ:Type} (A:α->DG) (C:β->γ) (G:DG->γ) (B:β->List α->List α) (P:β->α->Prop) (L:List β) (D:(L.map C).Nodup) (I:∀b∈L,∀a,(∀x,x∈B b a<->x∈a\/P b x)/\(∀x,P b x->G (A x)=C b)/\((a.map A).Nodup->(∀x∈a,G (A x)≠C b)->((B b a).map A).Nodup)) (a:List α):
 let r:=L.foldl (λ a b=>B b a) a
 (∀x,x∈r<->x∈a\/∃b∈L,P b x)/\((a.map A).Nodup->(∀x∈a,∀b∈L,G (A x)≠C b)->(r.map A).Nodup):=by
 induction L generalizing a with
 | nil=>exact⟨λ _=>by simp,λ h _=>h⟩
 | cons b bs ih =>
  simp only[Uq,List.nodup_cons]at D;simp only[Ux];have s:=I b Uu a;have i:=ih D.2 (λ y E=>I y (Ut _ E)) (B b a);refine⟨λ x=>by rw[i.1,s.1];simp only[U3,exists_eq_or_imp];tauto,λ F J=>?_⟩
  apply i.2 (s.2.2 F λ x H=>J x H b Uu);intro x H y E;rcases (s.1 x).mp H with hx'|hp
  · exact J x hx' y (Ut _ E)
  · rw[s.2.1 x hp];intro e;exact D.1 (List.mem_map.mpr ⟨y,E,e.symm⟩)
lemma Td{C:IX} (G:∀c∈C,c=DE 3 c.m) {A:ℕ} (L:IY (Ff C) A=true): DE 3 (JZ A)∈C/\(DE 3 (JZ A)).m.1=A/\∀B∈C,B.m.1=A->B=DE 3 (JZ A):=by
 rcases (NF C A).mp L with⟨J,D,E⟩;have K (c:CMeta) (hc:c.m.1=A):JZ A=c.m:=Uf (by change A%512=c.m.1;rw[<-hc,XJ c.m.isLt])
 have F:DE 3 (JZ A)=J:=by rw[K J E];exact (G J D).symm
 exact⟨F ▸ D,by rw[F,E],λ B I H=>by rw[G B I,<-K B H]⟩
def K8{α:Type} (F:ℕ) (A B:CMeta) (E:CMeta->CMeta->CMeta->CMeta->List α->List α) (a:List α) (D:CMeta):List α :=
 match Nat.beq (Nat.land D.m.1 (Nat.xor A.m.1 B.m.1)) (Nat.land A.m.1 (Nat.xor A.m.1 B.m.1)) with
 | false=>a
 | true=>let C:=Nat.sub (Nat.add B.m.1 D.m.1) A.m.1
  match IY F C with | false=>a | true=>E A B D (DE 3 (JZ C)) a
def K9{α:Type} (E:ℕ) (F:CMeta) (A B:IX) (C:CMeta->CMeta->CMeta->CMeta->List α->List α) (a:List α):List α :=
 B.foldl (λ D G=>A.foldl (K8 E F G C) D) a
lemma RW{α:Type} (D:α->DG) (S I:IX) (N K:CMeta->IX) (Z:(S.map (·.m)).Nodup) (d:∀A,((N A).map (·.m)).Nodup) (b:∀A,((K A).map (·.m)).Nodup) (i:∀c∈I,c=DE 3 c.m) (R:CMeta->CMeta->CMeta->CMeta->List α->List α) (P:CMeta->CMeta->CMeta->CMeta->α->Prop) (J:∀A∈S,∀B∈N A,∀C∈K A,∀br∈I,∀a, (∀x,x∈R A B C br a<->x∈a\/P A B C br x)/\(∀x,P A B C br x->D x=(A.m,B.m,C.m,br.m)) /\ ((a.map D).Nodup->(∀x∈a,(D x).1=A.m->(D x).2.1=B.m->(D x).2.2.1≠C.m)->((R A B C br a).map D).Nodup)):
 let W:=S.foldl (λ a A=>K9 (Ff I) A (K A) (N A) R a) []
 (W.map D).Nodup/\∀x,x∈W<->∃A∈S,∃B∈N A,∃C∈K A,∃br∈I,
  Nat.land C.m.1 (Nat.xor A.m.1 B.m.1)=Nat.land A.m.1 (Nat.xor A.m.1 B.m.1)/\br.m.1=Nat.sub (Nat.add B.m.1 C.m.1) A.m.1/\P A B C br x:=by
 have G:=OZ D (·.m) (·.1) (λ A a=>K9 (Ff I) A (K A) (N A) R a)
  (λ A x=>∃B∈N A,∃C∈K A,∃br∈I,Nat.land C.m.1 (Nat.xor A.m.1 B.m.1)=Nat.land A.m.1 (Nat.xor A.m.1 B.m.1)/\br.m.1=Nat.sub (Nat.add B.m.1 C.m.1) A.m.1/\P A B C br x)
  S Z (λ A G a=>by
   have F:=OZ D (λ B=>(A.m,B.m)) (λ q=>(q.1,q.2.1))
    (λ B V=>(K A).foldl (K8 (Ff I) A B R) V)
    (λ B x=>∃C∈K A,∃br∈I,Nat.land C.m.1 (Nat.xor A.m.1 B.m.1)=Nat.land A.m.1 (Nat.xor A.m.1 B.m.1)/\br.m.1=Nat.sub (Nat.add B.m.1 C.m.1) A.m.1/\P A B C br x)
    (N A) (by simpa only[Up,XY] using (d A).map (f:=(A.m,·)) λ _ _ h=>(Prod.mk.inj h).2)
    (λ B F V=>by
     have E:=OZ D (λ C=>(A.m,B.m,C.m)) (λ q=>(q.1,q.2.1,q.2.2.1)) (λ C Q=>K8 (Ff I) A B R Q C)
      (λ C x=>∃br∈I,Nat.land C.m.1 (Nat.xor A.m.1 B.m.1)=Nat.land A.m.1 (Nat.xor A.m.1 B.m.1)/\br.m.1=Nat.sub (Nat.add B.m.1 C.m.1) A.m.1/\P A B C br x)
      (K A) (by simpa only[Up,XY] using (b A).map (f:=λ m=>(A.m,B.m,m)) λ _ _ h=>(Prod.mk.inj (Prod.mk.inj h).2).2)
      (λ C E Q=>by
       dsimp only[K8];cases M:Nat.beq (Nat.land C.m.1 (Nat.xor A.m.1 B.m.1)) (Nat.land A.m.1 (Nat.xor A.m.1 B.m.1))
       · have e:Nat.land C.m.1 (Nat.xor A.m.1 B.m.1)≠Nat.land A.m.1 (Nat.xor A.m.1 B.m.1):=λ h=>by rw[Nat.beq_eq.mpr h]at M;exact Bool.noConfusion M
         exact⟨λ x=>⟨Or.inl,λ h=>h.elim id λ⟨_,_,hb,_⟩=>absurd hb e⟩,λ x ⟨br,hbr,_,_,H⟩=>by rw[(J A G B F C E br hbr Q).2.1 x H],λ h _=>h⟩
       · have g:=Nat.beq_eq.mp M;set Y:=Nat.sub (Nat.add B.m.1 C.m.1) A.m.1;cases X:IY (Ff I) Y
         · exact⟨λ x=>⟨Or.inl,λ h=>h.elim id λ⟨br,hbr,_,hbv,_⟩=>by have:=(NF I Y).mpr ⟨br,hbr,hbv⟩;rw[X]at this;exact Bool.noConfusion this⟩,λ x ⟨br,hbr,_,_,H⟩=>by rw[(J A G B F C E br hbr Q).2.1 x H],λ h _=>h⟩
         · have O:=Td i X;have hm:=J A G B F C E _ O.1 Q
           refine⟨λ x=>by rw[hm.1];exact⟨λ h=>h.elim Or.inl λ H=>Or.inr ⟨_,O.1,g,O.2.1,H⟩,λ h=>h.elim Or.inl λ⟨br',hbr',_,hbv,H⟩=>Or.inr (O.2.2 br' hbr' hbv ▸ H)⟩,
            λ x ⟨br,hbr,_,_,H⟩=>by rw[(J A G B F C E br hbr Q).2.1 x H],
            λ L T=>hm.2.2 L λ x U k j l=>T x U (by simp[k,j,l])⟩) V
     exact⟨E.1,λ x ⟨C,E,br,hbr,_,_,H⟩=>by rw[(J A G B F C E br hbr V).2.1 x H],λ L T=>E.2 L λ x U _ _ h=>T x U (congrArg (λ p=>(p.1,p.2.1)) h)⟩) a
   exact⟨F.1,λ x ⟨B,F,C,E,br,hbr,_,_,H⟩=>by rw[(J A G B F C E br hbr a).2.1 x H],λ L T=>F.2 L λ x U _ _ h=>T x U (congrArg Prod.fst h)⟩) []
 exact⟨G.2 List.nodup_nil (by simp),λ x=>by simpa using G.1 x⟩
lemma Si(B H:ℕ) (A:CMeta) (D E:IX) (a:List DG): Mu B H A A.m.1 D E a=K9 H A D E (λ A C F G a=>match Nat.ble (FK A C F G) B with | true=>(A.m,C.m,F.m,G.m)::a | false=>a) a:=by
 have I C a1:OW B H A C A.m.1 C.m.1 (Nat.xor A.m.1 C.m.1) (Nat.land A.m.1 (Nat.xor A.m.1 C.m.1)) D a1 =
  D.foldl (K8 H A C λ A C F G a=>match Nat.ble (FK A C F G) B with | true=>(A.m,C.m,F.m,G.m)::a | false=>a) a1:=by
  induction D generalizing a1 with | nil=>rfl | cons _ _ ih=>exact ih _
 induction E generalizing a with | nil=>rfl | cons C _ ih=>dsimp only[Mu];rw[ih];dsimp only[K9];rw[Ux,I]
lemma Sj(G:ℕ) (A:CMeta) (E F:IX) (a:List (DG×ℕ)): Kl G A A.m.1 E F a=K9 G A E F (λ A B C D a=>match Nat.ble (FK A B C D) 4 with | false=>a | true=>match HD A B C D with | true=>((A.m,B.m,C.m,D.m),IU A B C D)::a | false=>a) a:=by
 have H B a1:ME G A B A.m.1 B.m.1 (Nat.xor A.m.1 B.m.1) (Nat.land A.m.1 (Nat.xor A.m.1 B.m.1)) E a1 =
  E.foldl (K8 G A B λ A B C D a=>match Nat.ble (FK A B C D) 4 with | false=>a | true=>match HD A B C D with | true=>((A.m,B.m,C.m,D.m),IU A B C D)::a | false=>a) a1:=by
  induction E generalizing a1 with | nil=>rfl | cons _ _ ih=>exact ih _
 induction F generalizing a with | nil=>rfl | cons B _ ih=>dsimp only[Kl];rw[ih];dsimp only[K9];rw[Ux,H]
lemma Ot(s:ℕ):(Jp s).Nodup/\∀q,q∈Jp s<->q∈ET s:=by
 unfold Jp;cases U:Nat.ble s 4
 · have:¬s<=4:=by rw[<-Wp];simp[U]
   exact⟨List.nodup_nil,λ q=>by simp only[U4,false_iff,ET,V4,V5,VD];intro h;omega⟩
 · have n:s<=4:=Nat.ble_eq.mp U;set B:=Nat.sub 4 s;have K:=FC 0 (by omega);have H:=FC 1 (by omega);have J:=FC 2 (by omega);have L:=FC 3 (by omega)
   set i:=(Dz 0).filter λ c=>Nat.ble c.pop B;set e:=(Dz 1).filter λ c=>Nat.ble c.pop B;set c2:=(Dz 2).filter λ c=>Nat.ble c.pop B;set Y:=(Dz 3).filter λ c=>Nat.ble c.pop B
   have hm:=RW (α:=DG) id i Y (λ A=>e.filter λ C=>Nat.ble (J6 A C) B) (λ A=>c2.filter λ D=>Nat.ble (J7 A D) B)
    (Ja _ _ K.1) (λ _=>Ja _ _ (Ja _ _ H.1)) (λ _=>Ja _ _ (Ja _ _ J.1)) (λ c f=>(L.2.1 c (Ur f)).1)
    (λ A C D E a=>match Nat.ble (FK A C D E) B with | true=>(A.m,C.m,D.m,E.m)::a | false=>a)
    (λ A C D E q=>q=(A.m,C.m,D.m,E.m)/\Ei A.m.1 C.m.1 D.m.1 E.m.1<=B)
    (λ A P C Q D O E N a=>by
     have T:FK A C D E=Ei A.m.1 C.m.1 D.m.1 E.m.1:=by rw[(K.2.1 A (Ur P)).1,(H.2.1 C (Ur (Ur Q))).1,(J.2.1 D (Ur (Ur O))).1,(L.2.1 E (Ur N)).1];exact H1 _ _ _ _
     cases M:Nat.ble (FK A C D E) B
     · have:¬Ei A.m.1 C.m.1 D.m.1 E.m.1<=B:=by rw[<-T,<-Wp];simp[M]
       exact⟨λ q=>by simp[this],λ _ h=>h.1,λ h _=>h⟩
     · have W:Ei A.m.1 C.m.1 D.m.1 E.m.1<=B:=T ▸ Nat.ble_eq.mp M;exact⟨λ q=>by simp[W,or_comm],λ _ h=>h.1,λ R l=>by simp only[List.map_id]at R ⊢;exact List.nodup_cons.mpr ⟨λ hm=>l _ hm rfl rfl rfl,R⟩⟩)
   simp only[<-Si]at hm;refine⟨by have h:=hm.1;rwa[List.map_id]at h,λ q=>?_⟩
   dsimp only;rw[hm.2];simp only[ET,V4,V5,VD];constructor
   · rintro⟨A,P,C,Q,D,O,E,N,X,V,rfl,F⟩;dsimp only at F ⊢
     exact⟨(K.2.1 A (Ur P)).2.1,(H.2.1 C (Ur (Ur Q))).2.1,(J.2.1 D (Ur (Ur O))).2.1,(L.2.1 E (Ur N)).2.1,
      (Io _ _ _ _ A.m.isLt C.m.isLt D.m.isLt E.m.isLt).mpr ⟨X,V⟩,by change Ei A.m.1 C.m.1 D.m.1 E.m.1<=4-s at F;omega⟩
   · rcases q with⟨a,b,c,d⟩;rintro⟨g,j,Z,k,I,F⟩;have hp:=GI (q:=(a,b,c,d)) I F;dsimp only at F hp;have G:Ei a.1 b.1 c.1 d.1<=B:=by change Ei a.1 b.1 c.1 d.1<=4-s;omega
     have S:=(Io _ _ _ _ a.isLt b.isLt c.isLt d.isLt).mp I
     exact⟨DE 0 a,List.mem_filter.mpr ⟨K.2.2 a g (by omega),Nat.ble_eq.mpr ((EZ 0 (by omega) a).hp ▸ hp.1)⟩,
      DE 1 b,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨H.2.2 b j (by omega),Nat.ble_eq.mpr ((EZ 1 (by omega) b).hp ▸ hp.2.1)⟩,Nat.ble_eq.mpr ((N8 _ _ (DE 2 c) (DE 3 d)).trans (by rw[H1];exact G))⟩,
      DE 2 c,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨J.2.2 c Z (by omega),Nat.ble_eq.mpr ((EZ 2 (by omega) c).hp ▸ hp.2.2.1)⟩,Nat.ble_eq.mpr ((N9 (DE 0 a) (DE 1 b) _ (DE 3 d)).trans (by rw[H1];exact G))⟩,
      DE 3 d,List.mem_filter.mpr ⟨L.2.2 d k (by omega),Nat.ble_eq.mpr ((EZ 3 (by omega) d).hp ▸ hp.2.2.2)⟩,S.1,S.2,rfl,G⟩
lemma RD(s:ℕ):(Jp s).Nodup:=(Ot s).1
lemma LA(s:ℕ):(Jp s).toFinset=ET s:=by ext q;rw[Wx];exact (Ot s).2 q
def Hn(q:DG):ℕ×ℕ :=
 let B:=C6 q.1.1;let H:=C6 q.2.1.1;let I:=C6 q.2.2.1.1;let D:=4-B
 (List.range (D+1)).foldl (λ(A:ℕ×ℕ) (s:ℕ) =>
  let G:ℤ:=(s:ℤ)+(B:ℤ)-(I:ℤ);let t:=D-s;let F:ℤ:=(t:ℤ)+(B:ℤ)-(H:ℤ)
  if 0<=G/\G<=4/\0<=F/\F<=4 then let E:=G.toNat;let C:=F.toNat
   (max A.1 (max 2 (max (s+1) (max (E+1) (max (t+1) (C+1))))),max A.2 (s/2+E/2+t/2+C/2)) else A) (2,0)
lemma NY a b:Nat.beq a b=Nat.beq b a:=by rw[XX,XA,XA,eq_comm]
lemma HS(A:Fin 4) (m:ℕ): Fy A.1 m=Fy (match A.1 with | 0=>1 | 1=>0 | 2=>3 | _=>2) (Dc m) /\ Fy A.1 m=Fy (match A.1 with | 0=>2 | 1=>3 | 2=>0 | _=>1) (Dd m) /\ Fy A.1 m=Fy (match A.1 with | 0=>0 | 1=>2 | 2=>1 | _=>3) (DS m):=by refine⟨?_,?_,?_⟩<;>(fin_cases A<;>(unfold Fy Id Fo Fp Hw;simp only[Jm,KF,Jn,NY];ac_rfl))
lemma Fm(m:ℕ) (r c:Fin 3): C1 (Dc m) r c=C1 m r ⟨2-c.1,by omega⟩/\C1 (Dd m) r c=C1 m ⟨2-r.1,by omega⟩ c/\C1 (DS m) r c=C1 m c r:=by
 have A:∀a b:Bool,a.toNat=b.toNat->a=b:=by decide
 rcases Dh m with⟨k,f,G,I,a4,H,l,C,D⟩;rcases Dh (Dc m) with⟨X,Y,Q,Z,R,P,h,V,e⟩;rcases Dh (Dd m) with⟨B,E,S,d,J,K,O,M,U⟩;rcases Dh (DS m) with⟨L,W,N,i,F,T,g,j,n⟩
 refine⟨A _ _ ?_,A _ _ ?_,A _ _ ?_⟩<;>(fin_cases r<;>fin_cases c<;>simp only[Wz,W0,Fin.reduceFinMk]at * <;>
  simp[<-k,<-f,<-G,<-I,<-a4,<-H,<-l,<-C,<-D,<-X,<-Y,<-Q,<-Z,<-R,<-P,<-h,<-V,<-e,<-B,<-E,<-S,<-d,<-J,<-K,<-O,<-M,<-U,<-L,<-W,<-N,<-i,<-F,<-T,<-g,<-j,<-n,Jm,KF,Jn])
lemma OA(A:Fin 4) (m:ℕ):
 let G:=match A.1 with | 0=>1 | 1=>0 | 2=>3 | _=>2;let E:=match A.1 with | 0=>2 | 1=>3 | 2=>0 | _=>1;let H:=match A.1 with | 0=>0 | 1=>2 | 2=>1 | _=>3
 (Dm G (Dc m)&&&Dl G (Dc m)=(Dm A.1 m&&&Dl A.1 m)) /\
 (D2 G (Dc m)&&&Dv G (Dc m)=Da (D2 A.1 m&&&Dv A.1 m)) /\
 (Dm E (Dd m)&&&Dl E (Dd m)=Da (Dm A.1 m&&&Dl A.1 m)) /\
 (D2 E (Dd m)&&&Dv E (Dd m)=(D2 A.1 m&&&Dv A.1 m)) /\
 (Dm H (DS m)&&&Dl H (DS m)=(D2 A.1 m&&&Dv A.1 m)) /\
 (D2 H (DS m)&&&Dv H (DS m)=(Dm A.1 m&&&Dl A.1 m)):=by
 have I:∀(a b:Fin 8),(Da a.1&&&Da b.1)=Da (a.1&&&b.1):=by decide
 have D:∀(J M K:Fin 2),K.1+2*M.1+4*J.1=Da (J.1+2*M.1+4*K.1):=by decide
 rcases JX m with⟨P,T,N,S,U,Q,L,R,O⟩;have C:∀x y:Bool,(if y then 0 else 2)+(if x then 0 else 4)=Da ((if x then 0 else 1)+(if y then 0 else 2)):=by decide
 have B:∀x y:Bool,(if y then 0 else 1)+(if x then 0 else 2)=Da ((if x then 0 else 2)+(if y then 0 else 4)):=by decide
 have F:Dm A.1 m<8/\Dl A.1 m<8/\D2 A.1 m<8/\Dv A.1 m<8 :=
  ⟨by unfold Dm;dsimp only;split<;>split_ifs<;>omega,by unfold Dl;split_ifs<;>omega,by unfold D2;dsimp only;split<;>split_ifs<;>omega,by unfold Dv;split_ifs<;>omega⟩
 refine⟨?_,?_,?_,?_,?_,?_⟩
 · congr 1<;>(fin_cases A<;>(dsimp only;simp[Dm,Dl,Jm,NY,Vd]))
 · rw[<-I ⟨_,F.2.2.1⟩ ⟨_,F.2.2.2⟩];congr 1
   · fin_cases A<;>(unfold D2;dsimp only;simp only[Jm,NY,Vc,Ve,Vd];first | exact C _ _ | exact B _ _)
   · fin_cases A<;>(simp[Dv,Jm];first | exact D ⟨_,L⟩ ⟨_,R⟩ ⟨_,O⟩ | exact D ⟨_,P⟩ ⟨_,T⟩ ⟨_,N⟩)
 · rw[<-I ⟨_,F.1⟩ ⟨_,F.2.1⟩];congr 1
   · fin_cases A<;>(unfold Dm;dsimp only;simp only[KF,NY,Vc,Ve,Vd];first | exact C _ _ | exact B _ _ | (rw[Vu];exact C _ _) | (rw[Vu];exact B _ _))
   · fin_cases A<;>(simp[Dl,KF];first | exact D ⟨_,N⟩ ⟨_,Q⟩ ⟨_,O⟩ | exact D ⟨_,P⟩ ⟨_,S⟩ ⟨_,L⟩)
 · congr 1<;>(fin_cases A<;>(dsimp only;simp[D2,Dv,KF,NY,Vc,Ve,Vd]))
 · congr 1<;>(fin_cases A<;>(dsimp only;simp[Dm,D2,Dl,Dv,Jn,NY,Vc,Ve,Vd]))
 · congr 1<;>(fin_cases A<;>(dsimp only;simp[Dm,D2,Dl,Dv,Jn,NY,Vc,Ve,Vd]))
lemma H2 m:C6 (Dc m)=C6 m/\C6 (Dd m)=C6 m/\C6 (DS m)=C6 m:=by refine⟨?_,?_,?_⟩<;>(unfold C6;simp only[Jm,KF,Jn];ring)
lemma RX(E A D C F B H G J L I K z:ℕ): (E+A+D+z)+(max J (K+B-D)+max G (I+F-A)+max H (L+C-E)) = (C+F+B+z)+(max L (H+E-C)+max I (G+A-F)+max K (J+D-B)):=by
 have h:∀a b x y:ℕ,a+max x (y+b-a)=b+max y (x+a-b):=by intros;omega
 linarith [h E C H L,h A F G I,h D B J K]
lemma RY(A B C D:ℕ) (k:∀i:Fin 3,Cw A i.1+Cw D i.1=Cw B i.1+Cw C i.1) (l:∀i:Fin 3,CT A i.1+CT D i.1=CT B i.1+CT C i.1): Ei (Dc B) (Dc A) (Dc D) (Dc C)=Ei A B C D /\ Ei (Dd C) (Dd D) (Dd A) (Dd B)=Ei A B C D /\ Ei (DS A) (DS C) (DS B) (DS D)=Ei A B C D:=by
 have N:∀a b c d x y:ℕ,a+d=b+c->max x (y+d-b)=max x (y+c-a):=by intros;omega
 have F a (ha:a<8):BW (Da a) 0=BW a 2/\BW (Da a) 1=BW a 1/\BW (Da a) 2=BW a 0:=by have n:∀(x:Fin 8) (i:Fin 3),BW (Da x.1) i.1=BW x.1 (2-i.1):=(by decide);exact⟨n ⟨a,ha⟩ 0,n ⟨a,ha⟩ 1,n ⟨a,ha⟩ 2⟩
 have G cid m:(Dm cid m&&&Dl cid m)<8/\(D2 cid m&&&Dv cid m)<8 :=
  ⟨XZ Nat.and_le_left (by unfold Dm;dsimp only;split<;>split_ifs<;>omega),XZ Nat.and_le_left (by unfold D2;dsimp only;split<;>split_ifs<;>omega)⟩
 have K m i:Cw (Dc m) i=Cw m i:=by rcases i with _|_|_|i<;>(simp[Cw,Jm];try ring)
 have L m:CT (Dc m) 0=CT m 2/\CT (Dc m) 1=CT m 1/\CT (Dc m) 2=CT m 0:=by simp[CT,Jm]
 have H m:Cw (Dd m) 0=Cw m 2/\Cw (Dd m) 1=Cw m 1/\Cw (Dd m) 2=Cw m 0:=by simp[Cw,KF]
 have I m i:CT (Dd m) i=CT m i:=by rcases i with _|_|_|i<;>(simp[CT,KF];try ring)
 have M m i:Cw (DS m) i=CT m i:=by rcases i with _|_|_|i<;>simp[Cw,CT,Jn]
 have J m i:CT (DS m) i=Cw m i:=by rcases i with _|_|_|i<;>simp[Cw,CT,Jn]
 have e m:C6 m=Cw m 0+Cw m 1+Cw m 2:=by simp[C6,Cw];ring
 have g m:C6 m=CT m 0+CT m 1+CT m 2:=by simp[C6,CT];ring
 have P:=OA 0 A;have Q:=OA 1 B;have O:=OA 2 C;have R:=OA 3 D;have r:(3:Fin 4).1=3:=rfl;simp only[Uh,Ui,Uj,r]at P Q O R;have j:=k 0;have f:=k 1;have h:=k 2;have q:=l 0;have o:=l 1;have p:=l 2;simp only[Uh,Ui,Uj]at j f h q o p;refine⟨?_,?_,?_⟩
 · unfold Ei Kj Kk;dsimp only;have T:=F _ (G 0 A).2;have Z:=F _ (G 1 B).2;have S:=F _ (G 2 C).2;have W:=F _ (G 3 D).2
   rw[(H2 _).1,K,K,K,K,K,K,(L A).1,(L A).2.1,(L A).2.2,(L B).1,(L B).2.1,(L B).2.2,
    P.1,Q.1,O.1,R.1,P.2.1,Q.2.1,O.2.1,R.2.1,T.1,T.2.1,T.2.2,Z.1,Z.2.1,Z.2.2,S.1,S.2.1,S.2.2,W.1,W.2.1,W.2.2]
   have E:=Vc
   rw[E (BW (Dm 1 B&&&Dl 1 B) 0),E (BW (Dm 1 B&&&Dl 1 B) 1),E (BW (Dm 1 B&&&Dl 1 B) 2),
    E (BW (Dm 3 D&&&Dl 3 D) 0),E (BW (Dm 3 D&&&Dl 3 D) 1),E (BW (Dm 3 D&&&Dl 3 D) 2),
    N _ _ _ _ _ _ j,N _ _ _ _ _ _ f,N _ _ _ _ _ _ h,g B,g A]
   exact RX (CT B 0) (CT B 1) (CT B 2) (CT A 0) (CT A 1) (CT A 2) _ _ _ _ _ _ _
 · unfold Ei Kj Kk;dsimp only;have V:=F _ (G 0 A).1;have U:=F _ (G 1 B).1;have X:=F _ (G 2 C).1;have Y:=F _ (G 3 D).1
   rw[(H2 _).2.1,(H A).1,(H A).2.1,(H A).2.2,(H C).1,(H C).2.1,(H C).2.2,I,I,I,I,I,I,
    P.2.2.1,Q.2.2.1,O.2.2.1,R.2.2.1,P.2.2.2.1,Q.2.2.2.1,O.2.2.2.1,R.2.2.2.1,V.1,V.2.1,V.2.2,U.1,U.2.1,U.2.2,X.1,X.2.1,X.2.2,Y.1,Y.2.1,Y.2.2]
   have E:=Vc
   rw[E (BW (D2 2 C&&&Dv 2 C) 0),E (BW (D2 2 C&&&Dv 2 C) 1),E (BW (D2 2 C&&&Dv 2 C) 2),
    E (BW (D2 3 D&&&Dv 3 D) 0),E (BW (D2 3 D&&&Dv 3 D) 1),E (BW (D2 3 D&&&Dv 3 D) 2),
    N _ _ _ _ _ _ (by omega:CT A 0+CT D 0=CT C 0+CT B 0),N _ _ _ _ _ _ (by omega:CT A 1+CT D 1=CT C 1+CT B 1),
    N _ _ _ _ _ _ (by omega:CT A 2+CT D 2=CT C 2+CT B 2),e C,e A]
   have:=RX (Cw C 0) (Cw C 1) (Cw C 2) (Cw A 0) (Cw A 1) (Cw A 2)
    (if (BW (Dm 2 C&&&Dl 2 C) 0||BW (Dm 3 D&&&Dl 3 D) 0)=true then 1 else 0) (if (BW (Dm 2 C&&&Dl 2 C) 1||BW (Dm 3 D&&&Dl 3 D) 1)=true then 1 else 0) (if (BW (Dm 2 C&&&Dl 2 C) 2||BW (Dm 3 D&&&Dl 3 D) 2)=true then 1 else 0)
    (if (BW (Dm 0 A&&&Dl 0 A) 0||BW (Dm 1 B&&&Dl 1 B) 0)=true then 1 else 0) (if (BW (Dm 0 A&&&Dl 0 A) 1||BW (Dm 1 B&&&Dl 1 B) 1)=true then 1 else 0) (if (BW (Dm 0 A&&&Dl 0 A) 2||BW (Dm 1 B&&&Dl 1 B) 2)=true then 1 else 0) 0
   linarith
 · unfold Ei Kj Kk;dsimp only;rw[(H2 _).2.2,M,M,M,M,M,M,J,J,J,J,J,J,P.2.2.2.2.1,P.2.2.2.2.2,Q.2.2.2.2.1,Q.2.2.2.2.2,O.2.2.2.2.1,O.2.2.2.2.2,R.2.2.2.2.1,R.2.2.2.2.2];ring
lemma KJ{q x:DG} (M:q∈ET 0) (N:x∈Dk q):x∈ET 0:=by
 have E (y:DG) (C:y∈ET 0):Eo y∈ET 0/\Ej y∈ET 0/\Ed y∈ET 0:=by
  simp only[ET,V4,V5,VD,Vw]at C ⊢;rcases C with⟨G,H,F,J,A,D⟩
  have K (i:Fin 3):Cw y.1.1 i.1+Cw y.2.2.2.1 i.1=Cw y.2.1.1 i.1+Cw y.2.2.1.1 i.1:=by
   have B m:Cw m i.1 = ∑c:Fin 3,(C1 m i c).toNat:=by have h:=Dh m;fin_cases i<;>simp[Cw,Uk,h]
   rw[B,B,B,B,<-V6,<-V6];exact V3 rfl λ c _=>A i c
  have L (i:Fin 3):CT y.1.1 i.1+CT y.2.2.2.1 i.1=CT y.2.1.1 i.1+CT y.2.2.1.1 i.1:=by
   have B m:CT m i.1 = ∑r:Fin 3,(C1 m r i).toNat:=by have h:=Dh m;fin_cases i<;>simp[CT,Uk,h]
   rw[B,B,B,B,<-V6,<-V6];exact V3 rfl λ r _=>A r i
  have I:=RY y.1.1 y.2.1.1 y.2.2.1.1 y.2.2.2.1 K L
  refine⟨⟨(HS 1 _).1.symm.trans H,(HS 0 _).1.symm.trans G,(HS 3 _).1.symm.trans J,(HS 2 _).1.symm.trans F,
    λ r c=>by dsimp only[Eo];rw[(Fm _ _ _).1,(Fm _ _ _).1,(Fm _ _ _).1,(Fm _ _ _).1];exact (A r ⟨2-c.1,by omega⟩).symm,by simpa[Eo,I.1] using D⟩,
   ⟨(HS 2 _).2.1.symm.trans F,(HS 3 _).2.1.symm.trans J,(HS 0 _).2.1.symm.trans G,(HS 1 _).2.1.symm.trans H,
    λ r c=>by dsimp only[Ej];rw[(Fm _ _ _).2.1,(Fm _ _ _).2.1,(Fm _ _ _).2.1,(Fm _ _ _).2.1,Vu,Vu (C1 y.2.2.2.1 _ _).toNat];exact (A ⟨2-r.1,by omega⟩ c).symm,by simpa[Ej,I.2.1] using D⟩,
   ⟨(HS 0 _).2.2.symm.trans G,(HS 2 _).2.2.symm.trans F,(HS 1 _).2.2.symm.trans H,(HS 3 _).2.2.symm.trans J,
    λ r c=>by dsimp only[Ed];rw[(Fm _ _ _).2.2,(Fm _ _ _).2.2,(Fm _ _ _).2.2,(Fm _ _ _).2.2,Vu (C1 y.2.2.1.1 _ _).toNat];exact A c r,by simpa[Ed,I.2.2] using D⟩⟩
 exact N7 q M (λ y C=>(E y C).1) (λ y C=>(E y C).2.1) (λ y C=>(E y C).2.2) x N
lemma RZ(E tr F G:Ha):
 let C:=DE 0 E;let A:=DE 1 tr;let c2:=DE 2 F;let B:=DE 3 G
 (Hm (E,tr,F,G)).map En=[Ep C.pop C.m.1 A.m.1 c2.m.1 B.m.1,Ep A.pop A.fh C.fh B.fh c2.fh,
  Ep c2.pop c2.fv B.fv C.fv A.fv,Ep B.pop B.fhv c2.fhv A.fhv C.fhv,Ep C.pop C.tr c2.tr A.tr B.tr,
  Ep c2.pop c2.tfh C.tfh B.tfh A.tfh,Ep A.pop A.tfv B.tfv C.tfv c2.tfv,Ep B.pop B.tfhv A.tfhv c2.tfhv C.tfhv]:=by
 have D:=EZ 0 (by omega) E;have s1:=EZ 1 (by omega) tr;have s2:=EZ 2 (by omega) F;have s3:=EZ 3 (by omega) G
 simp only[Hm,Uq,List.map_nil,Eo,Ej,Ed,En,(H2 _).1,(H2 _).2.1,(H2 _).2.2,
  D.hm,D.hp,D.f0,D.f1,D.f2,D.f3,D.f4,D.f5,D.f6,s1.hm,s1.hp,s1.f0,s1.f1,s1.f2,s1.f3,s1.f4,s1.f5,s1.f6,
  s2.hm,s2.hp,s2.f0,s2.f1,s2.f2,s2.f3,s2.f4,s2.f5,s2.f6,s3.hm,s3.hp,s3.f0,s3.f1,s3.f2,s3.f3,s3.f4,s3.f5,s3.f6]
lemma PV(A B C D:Ha):HD (DE 0 A) (DE 1 B) (DE 2 C) (DE 3 D)=true<->Ev (A,B,C,D)=En (A,B,C,D):=by
 have F:=RZ A B C D;dsimp only at F
 have E (a:ℕ) (L:List ℕ):L.foldl min a=a<->∀y∈L,a<=y :=
  ⟨λ e y H=>e ▸ (MC L a).2.1 y H,λ h=>le_antisymm (MC L a).1 (by rcases (MC L a).2.2 with e|m;exact le_of_eq e.symm;exact h _ m)⟩
 have G:En (A,B,C,D)=Ep (DE 0 A).pop (DE 0 A).m.1 (DE 1 B).m.1 (DE 2 C).m.1 (DE 3 D).m.1:=by simpa only[Hm,Uq] using Option.some.inj (congrArg List.head? F)
 rw[show Ev (A,B,C,D)=((Hm (A,B,C,D)).map En).foldl min (En (A,B,C,D)) by simp[Ev,List.foldl_map],F,G,E]
 simp only[HD,Vb,Wp,U3,U4,VO,forall_eq_or_imp,forall_eq,VM,VD,VN]
lemma Sk(L:List ℕ):Gz L=L.toFinset.card:=by
 have A x M:H0 x M=true<->x∈M:=by
  induction M with | nil=>simp[H0] | cons y ys ih =>
   simp only[H0,U3];cases h:Nat.beq x y
   · simp[ih,show x≠y from λ e=>by rw[Nat.beq_eq.mpr e]at h;exact Bool.noConfusion h]
   · simp[Nat.beq_eq.mp h]
 induction L with
 | nil=>simp[Gz]
 | cons x xs ih =>
  simp only[Gz,List.toFinset_cons];cases h:H0 x xs
  · rw[Finset.card_insert_of_notMem (by rw[Wx,<-A];simp[h]),ih];change 1+xs.toFinset.card=xs.toFinset.card+1;omega
  · rw[Finset.insert_eq_of_mem (by rw[Wx,<-A];exact h),ih]
lemma Qo(B C A D:Ha):IU (DE 0 B) (DE 1 C) (DE 2 A) (DE 3 D)=In (B,C,A,D):=by
 have E:=RZ B C A D;dsimp only at E
 rw[IU,<-E,Sk,show ((Hm (B,C,A,D)).map En).toFinset=(Dk (B,C,A,D)).image En by ext;simp[Dk],
  Finset.card_image_of_injective _ (λ _ _ h=>Oq h),K7]
lemma UH{q:DG} (A:q∈ET 0) (hm:Ev q=En q):C6 q.2.1.1<=C6 q.1.1/\C6 q.2.2.1.1<=C6 q.1.1/\q.1.1<=DS q.1.1:=by
 simp only[ET,V4,V5,VD,Vw]at A;have E:=GI (s:=0) A.2.2.2.2.1 (by simpa using A.2.2.2.2.2)
 have C:En q<=En (Eo q):=hm ▸ Gv (FZ (Dq q));have D:En q<=En (Ej q):=hm ▸ Gv (Fa (Dq q));have B:En q<=En (Ed q):=hm ▸ Gv (FO (Dq q));simp only[En,Ep,Eo,Ej,Ed,(H2 _).1,(H2 _).2.1,(H2 _).2.2,Vo,Vp,Vn]at C D B
 have:=q.1.isLt;have:=q.2.1.isLt;have:=q.2.2.1.isLt;have:=q.2.2.2.isLt
 have:=HB q.1.1;have:=HB q.2.1.1;have:=HB q.2.2.1.1;have:=HB q.2.2.2.1
 have:=HC q.1.1;have:=HC q.2.1.1;have:=HC q.2.2.1.1;have:=HC q.2.2.2.1
 have:=Gl q.1.1;have:=Gl q.2.1.1;have:=Gl q.2.2.1.1;have:=Gl q.2.2.2.1;omega
lemma Li : (FI.map Prod.fst).Nodup/\∀x:DG×ℕ,x∈FI<->x.1∈ET 0/\Ev x.1=En x.1/\x.2=In x.1:=by
 unfold FI;have K:=FC 0 (by omega);have H:=FC 1 (by omega);have J:=FC 2 (by omega);have L:=FC 3 (by omega)
 set t:=(Dz 0).filter λ c=>Nat.ble c.m.1 c.tr;set r:=Dz 1;set c2:=Dz 2;set q:=Dz 3
 have hm:=RW (α:=DG×ℕ) Prod.fst t q
  (λ A=>r.filter λ tr=>Nat.ble tr.pop A.pop&&Nat.ble (J6 A tr) 4)
  (λ A=>c2.filter λ B=>Nat.ble B.pop A.pop&&Nat.ble (J7 A B) 4)
  (Ja _ _ K.1) (λ _=>Ja _ _ H.1) (λ _=>Ja _ _ J.1) (λ c g=>(L.2.1 c g).1)
  (λ A tr B C a=>match Nat.ble (FK A tr B C) 4 with | false=>a | true=>match HD A tr B C with | true=>((A.m,tr.m,B.m,C.m),IU A tr B C)::a | false=>a)
  (λ A tr B C x=>x.1=(A.m,tr.m,B.m,C.m)/\Ei A.m.1 tr.m.1 B.m.1 C.m.1<=4/\Ev x.1=En x.1/\x.2=In x.1)
  (λ A V tr W B R C P a=>by
   have S:=(K.2.1 A (Ur V)).1;have T:=(H.2.1 tr (Ur W)).1;have O:=(J.2.1 B (Ur R)).1;have U:=(L.2.1 C P).1;have D:FK A tr B C=Ei A.m.1 tr.m.1 B.m.1 C.m.1:=by rw[S,T,O,U];exact H1 _ _ _ _
   have e:HD A tr B C=true<->Ev (A.m,tr.m,B.m,C.m)=En (A.m,tr.m,B.m,C.m):=by rw[S,T,O,U];exact PV _ _ _ _
   have Z:IU A tr B C=In (A.m,tr.m,B.m,C.m):=by rw[S,T,O,U];exact Qo _ _ _ _
   cases M:Nat.ble (FK A tr B C) 4
   · have o:¬Ei A.m.1 tr.m.1 B.m.1 C.m.1<=4:=by rw[<-D,<-Wp];simp[M]
     exact⟨λ x=>⟨Or.inl,λ h=>h.elim id λ hp=>absurd hp.2.1 o⟩,λ _ h=>h.1,λ h _=>h⟩
   · have l:Ei A.m.1 tr.m.1 B.m.1 C.m.1<=4:=D ▸ Nat.ble_eq.mp M;cases G:HD A tr B C
     · have k:Ev (A.m,tr.m,B.m,C.m)≠En (A.m,tr.m,B.m,C.m):=λ g=>by rw[e.mpr g]at G;exact Bool.noConfusion G
       exact⟨λ x=>⟨Or.inl,λ h=>h.elim id λ hp=>by rw[hp.1]at hp;exact absurd hp.2.2.1 k⟩,λ _ h=>h.1,λ h _=>h⟩
     · have E:=e.mp G
       refine⟨λ x=>by simp only[U3];exact⟨λ h=>h.elim (λ p=>Or.inr (p ▸ ⟨rfl,l,E,Z⟩)) Or.inl,λ h=>h.elim Or.inr λ⟨F,_,_,hx2⟩=>Or.inl (Un F (hx2.trans (by rw[F];exact Z.symm)))⟩,
        λ _ h=>h.1,λ j u=>List.nodup_cons.mpr ⟨λ hm=>by rcases List.mem_map.mp hm with⟨x,v,F⟩;exact u x v (by rw[F]) (by rw[F]) (by rw[F]),j⟩⟩)
 simp only[<-Sj]at hm;refine⟨hm.1,λ x=>?_⟩;dsimp only;rw[hm.2];constructor
 · rintro⟨A,V,tr,W,B,R,C,P,n,i,F,D,E,N⟩
   refine⟨?_,E,N⟩;simp only[ET,V4,V5,VD,Vw];rw[F]
   exact⟨(K.2.1 A (Ur V)).2.1,(H.2.1 tr (Ur W)).2.1,(J.2.1 B (Ur R)).2.1,(L.2.1 C P).2.1,(Io _ _ _ _ A.m.isLt tr.m.isLt B.m.isLt C.m.isLt).mpr ⟨n,i⟩,D⟩
 · rintro⟨f,E,N⟩;have Q:=UH f E
   simp only[ET,V4,V5,VD,Vw]at f;rcases f with⟨S,T,O,U,I,D⟩;have hp:=GI (s:=0) I (by simpa using D)
   have X:=EZ 0 (by omega) x.1.1;have s1:=EZ 1 (by omega) x.1.2.1;have s2:=EZ 2 (by omega) x.1.2.2.1
   have Y:=(Io _ _ _ _ x.1.1.isLt x.1.2.1.isLt x.1.2.2.1.isLt x.1.2.2.2.isLt).mp I
   exact⟨DE 0 x.1.1,List.mem_filter.mpr ⟨K.2.2 x.1.1 S (by omega),Nat.ble_eq.mpr (by rw[X.hm,X.f3];exact Q.2.2)⟩,
    DE 1 x.1.2.1,List.mem_filter.mpr ⟨H.2.2 x.1.2.1 T (by omega),(Vb _ _).mpr ⟨Nat.ble_eq.mpr (by rw[s1.hp,X.hp];exact Q.1),Nat.ble_eq.mpr ((N8 _ _ (DE 2 x.1.2.2.1) (DE 3 x.1.2.2.2)).trans (by rw[H1];exact D))⟩⟩,
    DE 2 x.1.2.2.1,List.mem_filter.mpr ⟨J.2.2 x.1.2.2.1 O (by omega),(Vb _ _).mpr ⟨Nat.ble_eq.mpr (by rw[s2.hp,X.hp];exact Q.2.1),Nat.ble_eq.mpr ((N9 (DE 0 x.1.1) (DE 1 x.1.2.1) _ (DE 3 x.1.2.2.2)).trans (by rw[H1];exact D))⟩⟩,
    DE 3 x.1.2.2.2,L.2.2 x.1.2.2.2 U (by omega),Y.1,Y.2,by rcases x.1 with⟨a,b,c,d⟩;rfl,D,E,N⟩
lemma Jy{x:DG×ℕ} (A:x∈FI):x.1∈ET 0:=((Li.2 x).mp A).1
lemma IZ(f:DG->ℤ) (A:∀q∈ET 0,∀x∈Dk q,x∈ET 0) (T:∀q∈ET 0,f (Eo q)=f q) (Q:∀q∈ET 0,f (Ej q)=f q) (S:∀q∈ET 0,f (Ed q)=f q): (∑q∈ET 0,f q)=(FI.map λ x=>(x.2:ℤ)*f x.1).sum:=by
 have C:=Li;generalize hG:FI=G at C ⊢;set R:List DG:=G.map Prod.fst
 have D r:r∈R<->r∈ET 0/\Ev r=En r:=by simp only[R,List.mem_map];exact⟨λ⟨x,I,h⟩=>h ▸ ⟨((C.2 x).mp I).1,((C.2 x).mp I).2.1⟩,λ⟨E,hm⟩=>⟨(r,In r),(C.2 (r,In r)).mpr ⟨E,hm,rfl⟩,rfl⟩⟩
 have H:Set.PairwiseDisjoint (R.toFinset:Set DG) Dk:=λ U M q2 N K=>by
  rw[Finset.mem_coe,Wx,D]at M N;exact KI K M.2 N.2
 have J:ET 0=R.toFinset.biUnion Dk:=by
  ext q;simp only[Finset.mem_biUnion,Wx,D];constructor
  · intro E;obtain⟨r,hr,hk⟩:=Hb q;exact⟨r,⟨A q E r hr,(MD hr).trans hk.symm⟩,(F0 hr).symm ▸ Dq q⟩
  · rintro⟨r,⟨F,_⟩,hqr⟩;exact A r F q hqr
 rw[J,Finset.sum_biUnion H]
 have L r (hr:r∈R.toFinset): ∑q∈Dk r,f q=(In r:ℤ)*f r:=by
  have F:r∈ET 0:=((D r).mp (List.mem_toFinset.mp hr)).1
  have O:∀q∈Dk r,f q=f r:=λ q E =>
   (N7 (P:=λ y=>y∈ET 0/\f y=f r) r ⟨F,rfl⟩
    (λ y B=>⟨A _ B.1 _ (FZ (Dq y)),(T y B.1).trans B.2⟩)
    (λ y B=>⟨A _ B.1 _ (Fa (Dq y)),(Q y B.1).trans B.2⟩)
    (λ y B=>⟨A _ B.1 _ (FO (Dq y)),(S y B.1).trans B.2⟩) q E).2
  rw[V3 rfl O,Finset.sum_const,nsmul_eq_mul,<-K7]
 rw[V3 rfl L,XS _ C.1];simp only[R,Up];exact congrArg List.sum (Uv λ x I=>by dsimp only[Function.comp_apply];rw[((C.2 x).mp I).2.2])
lemma Vec26.get_zero (i:ℕ) (A:i<26):(Vec26.zero:Xj Tet).get i=Tet.zero :=
 Xc (λ _=>Tet.zero) A
abbrev Xf:=@Vec26.get_zero
lemma Vec26.get_add (u v:Xj Tet) {i:ℕ} (A:i<26): (Vec26.add u v).get i=(u.get i).add (v.get i):=
 Xc (λ k=>(u.get k).add (v.get k)) A
abbrev Xd:=@Vec26.get_add
lemma Tet.ext_get {x y:Tet} (h:∀a b c:ℕ,a+b+c<=4->x.get a b c=y.get a b c):x=y :=
 (Tet.ext_iff x y).mpr h
abbrev Xi:=@Tet.ext_get
def DN{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool):Fin (6+m)->Fin (6+m)->Bool :=
 λ i j=>g i ⟨5+m-j.1,by omega⟩
def De{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool):Fin (6+m)->Fin (6+m)->Bool :=
 λ i j=>g ⟨5+m-i.1,by omega⟩ j
def EO{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool):Fin (6+m)->Fin (6+m)->Bool :=
 λ i j=>g j i
lemma Gm{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool):DN (DN g)=g:=by funext i j;simp only[DN];congr 1;apply Uf;dsimp;omega
lemma Ip{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool):De (De g)=g:=by funext i j;simp only[De];congr 1;apply Uf;dsimp;omega
lemma GX{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool):EO (EO g)=g:=by funext i j;rfl
lemma Iq(M:Fin 3->Fin 3->Bool): (B2 (λ r c=>M r ⟨2-c.1,by omega⟩)).1=Dc (B2 M).1:=by have h:=Dh (B2 M).1;simp only[Eu]at h;rw[Dc,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2];simp[B2,Uk];ring
lemma Ir(M:Fin 3->Fin 3->Bool): (B2 (λ r c=>M ⟨2-r.1,by omega⟩ c)).1=Dd (B2 M).1:=by have h:=Dh (B2 M).1;simp only[Eu]at h;rw[Dd,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2];simp[B2,Uk];ring
lemma IJ(M:Fin 3->Fin 3->Bool): (B2 (λ r c=>M c r)).1=DS (B2 M).1:=by have h:=Dh (B2 M).1;simp only[Eu]at h;rw[DS,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2];simp[B2,Uk];ring
lemma M7{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool): (B2 (DM (DN g)),B2 (DX (DN g)), B2 (DV (DN g)),B2 (Dg (DN g))) = Eo (B2 (DM g),B2 (DX g),B2 (DV g),B2 (Dg g)):=by
 have D:DM (DN g)=λ r c=>DX g r ⟨2-c.1,by omega⟩:=by funext r c;simp only[DM,DX,DN];congr 1;apply Uf;dsimp;omega
 have C:DX (DN g)=λ r c=>DM g r ⟨2-c.1,by omega⟩:=by funext r c;simp only[DM,DX,DN];congr 1;apply Uf;dsimp;omega
 have A:DV (DN g)=λ r c=>Dg g r ⟨2-c.1,by omega⟩:=by funext r c;simp only[DV,Dg,DN];congr 1;apply Uf;dsimp;omega
 have B:Dg (DN g)=λ r c=>DV g r ⟨2-c.1,by omega⟩:=by funext r c;simp only[DV,Dg,DN];congr 1;apply Uf;dsimp;omega
 rw[D,C,A,B]
 exact Un (Uf (Iq _)) (Un (Uf (Iq _))
  (Un (Uf (Iq _)) (Uf (Iq _))))
lemma M8{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool): (B2 (DM (De g)),B2 (DX (De g)), B2 (DV (De g)),B2 (Dg (De g))) = Ej (B2 (DM g),B2 (DX g),B2 (DV g),B2 (Dg g)):=by
 have D:DM (De g)=λ r c=>DV g ⟨2-r.1,by omega⟩ c:=by funext r c;simp only[DM,DV,De];congr 1;apply Uf;dsimp;omega
 have C:DX (De g)=λ r c=>Dg g ⟨2-r.1,by omega⟩ c:=by funext r c;simp only[DX,Dg,De];congr 1;apply Uf;dsimp;omega
 have A:DV (De g)=λ r c=>DM g ⟨2-r.1,by omega⟩ c:=by funext r c;simp only[DM,DV,De];congr 1;apply Uf;dsimp;omega
 have B:Dg (De g)=λ r c=>DX g ⟨2-r.1,by omega⟩ c:=by funext r c;simp only[DX,Dg,De];congr 1;apply Uf;dsimp;omega
 rw[D,C,A,B]
 exact Un (Uf (Ir _)) (Un (Uf (Ir _))
  (Un (Uf (Ir _)) (Uf (Ir _))))
lemma MF{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool): (B2 (DM (EO g)),B2 (DX (EO g)), B2 (DV (EO g)),B2 (Dg (EO g))) = Ed (B2 (DM g),B2 (DX g),B2 (DV g),B2 (Dg g)):=by
 have D:DM (EO g)=λ r c=>DM g c r:=rfl;have C:DX (EO g)=λ r c=>DV g c r:=rfl;have A:DV (EO g)=λ r c=>DX g c r:=rfl;have B:Dg (EO g)=λ r c=>Dg g c r:=rfl;rw[D,C,A,B]
 exact Un (Uf (IJ _)) (Un (Uf (IJ _))
  (Un (Uf (IJ _)) (Uf (IJ _))))
lemma Fb{m:ℕ} (hm:1<=m) (g:Fin (6+m)->Fin (6+m)->Bool) (F C E D:Fin m->Bool): DQ m hm (DN g) (λ j=>F ⟨m-1-j.1,by omega⟩) (λ j=>C ⟨m-1-j.1,by omega⟩) D E↔DQ m hm g F C E D:=by
 have G:∀(I:Fin (6+m)->Fin (6+m)->Bool) (iTC iBC iML iMR:Fin m->Bool),
     DQ m hm I iTC iBC iML iMR ->
     DQ m hm (DN I) (λ j=>iTC ⟨m-1-j.1,by omega⟩)
       (λ j=>iBC ⟨m-1-j.1,by omega⟩) iMR iML:=by
   intro I iTC iBC iML iMR ⟨hbs,hTC,hBC,hML,hMR,hnbr⟩;refine⟨?_,?_,?_,?_,?_,?_⟩
   · intro r c K L;rw[<-hbs r (3-c) K (by omega)]
     apply Finset.sum_bij (λ p _=>(p.1,⟨5+m-p.2.1,by omega⟩))
     · intro p H;simp only[V4,V5,VD]at H ⊢;omega
     · intro M _ N _ h;simp only[Um,Ue]at h;exact Un (Uf h.1) (Uf (by omega))
     · intro p H;simp only[V4,V5,VD]at H;refine⟨(p.1,⟨5+m-p.2.1,by omega⟩),?_,Un rfl (Uf (by dsimp;omega))⟩
       simp only[V4,V5,VD];omega
     · intro _ _;rfl
   · intro j B;have:=hTC ⟨m-1-j.1,by omega⟩ B
     simp only[DY,CB,DN]at this ⊢
     convert this using 2<;>(apply Uf;dsimp;omega)
   · intro j B;have:=hBC ⟨m-1-j.1,by omega⟩ B
     simp only[D4,CB,DN]at this ⊢
     convert this using 2<;>(apply Uf;dsimp;omega)
   · intro i A;have:=hMR i A;simp only[Dr,Eg,CB,DN]at this ⊢
     convert this using 2<;>(apply Uf;dsimp;omega)
   · intro i A;have:=hML i A;simp only[Dr,Eg,CB,DN]at this ⊢
     convert this using 2<;>(apply Uf;dsimp;omega)
   · intro p H;obtain⟨q,hadj,heq⟩:=hnbr (p.1,⟨5+m-p.2.1,by omega⟩) (by dsimp;omega)
     refine⟨(q.1,⟨5+m-q.2.1,by omega⟩),?_,?_⟩
     · rcases hadj with⟨A,B | B⟩ | ⟨B,A | A⟩
       · left;exact⟨A,Or.inr (by dsimp at B ⊢;omega)⟩
       · left;exact⟨A,Or.inl (by dsimp at B ⊢;omega)⟩
       · right;exact⟨Uf (by have:=congrArg Fin.val B;dsimp at this ⊢;omega),Or.inl A⟩
       · right;exact⟨Uf (by have:=congrArg Fin.val B;dsimp at this ⊢;omega),Or.inr A⟩
     · simp only[DN];convert heq using 2;apply Uf;dsimp;omega
 constructor
 · intro h;have J:=G _ _ _ _ _ h;rw[Gm]at J
   convert J using 1
   · funext j;congr 1;apply Uf;dsimp;omega
   · funext j;congr 1;apply Uf;dsimp;omega
 · exact G g F C E D
lemma Ft{m:ℕ} (hm:1<=m) (g:Fin (6+m)->Fin (6+m)->Bool) (E B D C:Fin m->Bool): DQ m hm (EO g) D C E B↔DQ m hm g E B D C:=by
 have A:∀(G:Fin (6+m)->Fin (6+m)->Bool) (iTC iBC iML iMR:Fin m->Bool),
    DQ m hm G iTC iBC iML iMR ->
    DQ m hm (EO G) iML iMR iTC iBC:=by
  intro G iTC iBC iML iMR ⟨hbs,hTC,hBC,hML,hMR,hnbr⟩;refine⟨GG hbs,hML,hMR,hTC,hBC,λ p I=>?_⟩;obtain⟨q,hadj,heq⟩:=hnbr (p.2,p.1) (by dsimp;omega)
  refine⟨(q.2,q.1),?_,heq⟩
  rcases hadj with⟨F,H⟩ | ⟨H,F⟩
  · right;exact⟨F,H⟩
  · left;exact⟨H,F⟩
 exact⟨λ h=>by simpa[GX] using A _ _ _ _ _ h,A _ _ _ _ _⟩
lemma F9{m:ℕ} (hm:1<=m) (g:Fin (6+m)->Fin (6+m)->Bool) (B A D C:Fin m->Bool): DQ m hm (De g) A B (λ i=>D ⟨m-1-i.1,by omega⟩) (λ i=>C ⟨m-1-i.1,by omega⟩)↔DQ m hm g B A D C:=by
 have E:De g=EO (DN (EO g)):=by funext i j;rfl
 rw[E,Ft,Fb,Ft]
lemma KK{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool): DR m m (DN g)↔DR m m g:=by
 have C:∀E:Fin (6+m)->Fin (6+m)->Bool,DR m m E->DR m m (DN E):=by
  intro E ⟨hbs,hnbr⟩;refine⟨λ r c F G=>?_,λ p=>?_⟩
  · rw[<-hbs r (3-c) F (by omega)]
    apply Finset.sum_bij (λ p _=>(p.1,⟨5+m-p.2.1,by omega⟩))
    · intro p D;simp only[V4,V5,VD]at D ⊢;omega
    · intro H _ I _ h;simp only[Um,Ue]at h;exact Un (Uf h.1) (Uf (by omega))
    · intro p D;simp only[V4,V5,VD]at D;refine⟨(p.1,⟨5+m-p.2.1,by omega⟩),?_,Un rfl (Uf (by dsimp;omega))⟩
      simp only[V4,V5,VD];omega
    · intro _ _;rfl
  · obtain⟨q,hadj,heq⟩:=hnbr (p.1,⟨5+m-p.2.1,by omega⟩)
    refine⟨(q.1,⟨5+m-q.2.1,by omega⟩),?_,?_⟩
    · rcases hadj with⟨A,B | B⟩ | ⟨B,A | A⟩
      · left;exact⟨A,Or.inr (by dsimp at B ⊢;omega)⟩
      · left;exact⟨A,Or.inl (by dsimp at B ⊢;omega)⟩
      · right;exact⟨Uf (by have:=congrArg Fin.val B;dsimp at this ⊢;omega),Or.inl A⟩
      · right;exact⟨Uf (by have:=congrArg Fin.val B;dsimp at this ⊢;omega),Or.inr A⟩
    · simp only[DN];convert heq using 2;apply Uf;dsimp;omega
 exact⟨λ h=>by simpa[Gm] using C _ h,C g⟩
lemma H9{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool): DR m m (EO g)↔DR m m g:=by
 have A:∀B:Fin (6+m)->Fin (6+m)->Bool,DR m m B->DR m m (EO B):=by
  intro B ⟨hbs,hnbr⟩;refine⟨GG hbs,λ p=>?_⟩;obtain⟨q,hadj,heq⟩:=hnbr (p.2,p.1);refine⟨(q.2,q.1),?_,heq⟩;rcases hadj with⟨D,C⟩ | ⟨C,D⟩
  · right;exact⟨D,C⟩
  · left;exact⟨C,D⟩
 exact⟨λ h=>by simpa[GX] using A _ h,A g⟩
lemma NZ{m:ℕ} (g:Fin (6+m)->Fin (6+m)->Bool): DR m m (De g)↔DR m m g:=by
 have A:De g=EO (DN (EO g)):=by funext i j;rfl
 rw[A,H9,KK,H9]
def Ex(t:Xk):ℕ->ℕ
 | 0=>t.s0 | 1=>t.s1 | 2=>t.s2 | 3=>t.s3 | _=>t.s4
def EX(k:ℕ) (C B:Xj Xk):Bool :=
 (List.range 26).all λ A=>Ex (C.get A) k==Ex (B.get A) k
def Ek(k:ℕ) (C B D:Xj Xk):Bool :=
 (List.range 26).all λ A =>
  Ex (C.get A) k+Ex (D.get A) k==2*Ex (B.get A) k
def HN(k:ℕ) (C B D E:Xj Xk):Bool :=
 (List.range 26).all λ A =>
  Ex (E.get A) k+3*Ex (B.get A) k==3*Ex (D.get A) k+Ex (C.get A) k
lemma Ju(t:Xk) (k:ℕ):Ex t k=t.getDeg k:=by rcases k with _ | _ | _ | _ | _ | k<;>rfl
lemma Qp(x y:Xk) (k:ℕ):Ex (x.add y) k=Ex x k+Ex y k:=by rcases k with _ | _ | _ | _ | _ | k<;>rfl
lemma Ew(A B:Fin 26->Xj Tet) (C k:ℕ) (D:C<26): Ex ((BU (λ l=>Vec26.add (A l) (B l))).get C) k = Ex ((BU A).get C) k+Ex ((BU B).get C) k:=by
 simp only[BU,Xc _ D]
 have E:F8 (λ l=>(Vec26.add (A l) (B l)).get C) =
   (F8 (λ l=>(A l).get C)).add (F8 (λ l=>(B l).get C)):=by
  have:(λ l=>(Vec26.add (A l) (B l)).get C)=λ l=>((A l).get C).add ((B l).get C):=by funext l;exact Xd _ _ D
  rw[this,Kh]
 rw[E,Qp]
lemma IV{F1 F2:Fin 26->Xj Tet} {k:ℕ} (I:k<=4) (H:∀l:Fin 26,∀A<26,∀a b c,a+b+c=k->((F1 l).get A).get a b c<2^40) (G:∀l:Fin 26,∀A<26,∀a b c,a+b+c=k->((F2 l).get A).get a b c<2^40) (D:EX k (BU F1) (BU F2)=true): ∀l:Fin 26,∀A<26,∀a b c,a+b+c=k -> ((F1 l).get A).get a b c=((F2 l).get A).get a b c:=by intro l A B a b c F;simp only[EX,W8,Wy,VI]at D;have C:=D A B;rw[Ju,Ju,BU,BU,Xc _ B,Xc _ B]at C;exact NW I (λ E=>H E A B) (λ E=>G E A B) C l a b c F
lemma Na{F:ℕ->Fin 26->Xj Tet} {m0 k:ℕ} (H:k<=4) (B:∀n∈[m0,m0+1],∀l:Fin 26,∀A<26,∀a b c,a+b+c=k->((F n l).get A).get a b c<2^40) (E:EX k (BU (F m0)) (BU (F (m0+1)))=true): ∀l:Fin 26,∀A<26,∀a b c,a+b+c=k -> DP 1 (λ n=>(((F n l).get A).get a b c:ℤ)) m0=0:=by
 have G:=IV H (B m0 (by simp)) (B (m0+1) (by simp)) E
 intro l A D a b c C;simp only[DP,Δ];rw[G l A D a b c C];ring
lemma Nb{F:ℕ->Fin 26->Xj Tet} {m0 k:ℕ} (K:k<=4) (D:∀n∈[m0,m0+1,m0+2],∀l:Fin 26,∀B<26,∀a b c,a+b+c=k->((F n l).get B).get a b c<2^38) (C:Ek k (BU (F m0)) (BU (F (m0+1))) (BU (F (m0+2)))=true): ∀l:Fin 26,∀B<26,∀a b c,a+b+c=k -> DP 2 (λ n=>(((F n l).get B).get a b c:ℤ)) m0=0:=by
 let E:Fin 26->Xj Tet:=λ l=>Vec26.add (F m0 l) (F (m0+2) l);let G:Fin 26->Xj Tet:=λ l=>Vec26.add (F (m0+1) l) (F (m0+1) l)
 have H:EX k (BU E) (BU G)=true:=by
  simp only[EX,Ek,W8,Wy,VI]at C ⊢;intro B A;rw[Ew (F m0) (F (m0+2)) B k A,Ew (F (m0+1)) (F (m0+1)) B k A]
  have:=C B A;omega
 have J:=IV (F1:=E) (F2:=G) K
  (λ l B A a b c h=>by
   dsimp only[E];rw[Xd _ _ A,Xg]
   have:=D m0 (by simp) l B A a b c h;have:=D (m0+2) (by simp) l B A a b c h;omega)
  (λ l B A a b c h=>by
   dsimp only[G];rw[Xd _ _ A,Xg]
   have:=D (m0+1) (by simp) l B A a b c h;omega) H
 intro l B A a b c I;have h:=J l B A a b c I;dsimp only[E,G]at h;rw[Xd _ _ A,Xd _ _ A,Xg,Xg]at h;simp only[DP,Δ,W2,Nat.reduceAdd];omega
lemma Nc{F:ℕ->Fin 26->Xj Tet} {m0 k:ℕ} (M:k<=4) (C:∀n∈[m0,m0+1,m0+2,m0+3],∀l:Fin 26,∀A<26,∀a b c,a+b+c=k->((F n l).get A).get a b c<2^37) (G:HN k (BU (F m0)) (BU (F (m0+1))) (BU (F (m0+2))) (BU (F (m0+3)))=true): ∀l:Fin 26,∀A<26,∀a b c,a+b+c=k -> DP 3 (λ n=>(((F n l).get A).get a b c:ℤ)) m0=0:=by
 let D:Fin 26->Xj Tet:=λ l=>Vec26.add (F (m0+3) l) (Vec26.add (F (m0+1) l) (Vec26.add (F (m0+1) l) (F (m0+1) l)));let E:Fin 26->Xj Tet:=λ l=>Vec26.add (F (m0+2) l) (Vec26.add (F (m0+2) l) (Vec26.add (F (m0+2) l) (F m0 l)))
 have H:EX k (BU D) (BU E)=true:=by
  simp only[EX,HN,W8,Wy,VI]at G ⊢;intro A B
  have K:Ex ((BU D).get A) k=Ex ((BU (F (m0+3))).get A) k +
    3*Ex ((BU (F (m0+1))).get A) k:=by
   dsimp only[D];rw[Ew _ _ A k B,Ew _ _ A k B,Ew _ _ A k B];omega
  have L:Ex ((BU E).get A) k=3*Ex ((BU (F (m0+2))).get A) k +
    Ex ((BU (F m0)).get A) k:=by
   dsimp only[E];rw[Ew _ _ A k B,Ew _ _ A k B,Ew _ _ A k B];omega
  rw[K,L];exact G A B
 have J:=IV (F1:=D) (F2:=E) M
  (λ l A B a b c h=>by
   dsimp only[D];simp only[Xd _ _ B,Xg]
   have:=C (m0+3) (by simp) l A B a b c h;have:=C (m0+1) (by simp) l A B a b c h;omega)
  (λ l A B a b c h=>by
   dsimp only[E];simp only[Xd _ _ B,Xg]
   have:=C (m0+2) (by simp) l A B a b c h;have:=C m0 (by simp) l A B a b c h;omega) H
 intro l A B a b c I;have h:=J l A B a b c I;dsimp only[D,E]at h;simp only[Xd _ _ B,Xg]at h;simp only[DP,Δ,W2,Nat.reduceAdd];omega
lemma Lp{F:ℕ->ℕ->ℕ->ℕ->ℤ} {k:ℕ} (D:∀A<26,∀a b c,a+b+c+1<=k->F A a b c=0) (A a b c:ℕ) (C:a+b+c<=k): Gk true true F A a b c=0:=by
 simp only[Gk];split_ifs with hbad hle
 · rfl
 · apply Finset.sum_eq_zero;intro B _;split_ifs
   · have E:(BW (Bx A) 2).toNat=1:=by
      simp only[Vb,bne_iff_ne,VD,not_not]at hbad;rw[hbad];rfl
     exact D B.1 B.isLt _ _ _ (by omega)
   · rfl
 · rfl
lemma HO{d m0 k:ℕ} (F:ℕ->Xj Tet) (H:∀m,m0<=m->∀A<26,∀a b c,a+b+c+1<=k -> DP d (λ n=>(((F n).get A).get a b c:ℤ)) m=0): ∀m,m0<=m->∀A<26,∀a b c,a+b+c<=k -> DP d (λ n=>(((CL 2 true true (F n)).get A).get a b c:ℤ)) m=0:=by
 intro m hm A C a b c D;by_cases E:a+b+c<=4
 · have B:(λ n=>(((CL 2 true true (F n)).get A).get a b c:ℤ)) =
     λ n=>Gk true true (λ s x y z=>(((F n).get s).get x y z:ℤ)) A a b c:=by
    funext n;exact Im true true (F n) A C a b c E
   rw[B,L6];exact Lp (H m hm) A a b c D
 · have G:∀t:Tet,t.get a b c=0:=λ t=>by
    rcases a with _ | _ | _ | _ | _ | a<;>rcases b with _ | _ | _ | _ | _ | b <;>
     rcases c with _ | _ | _ | _ | _ | c<;>first | omega | rfl
   simp only[G,Vq];exact FN d m
lemma E4{d m0 k:ℕ} (C A:Bool) (F:ℕ->Xj Tet) (I:k<=4) (H:∀m,m0<=m->∀B<26,∀a b c,a+b+c<=k -> DP d (λ n=>(((F n).get B).get a b c:ℤ)) m=0): ∀m,m0<=m->∀B<26,∀a b c,a+b+c<=k -> DP d (λ n=>(((CL 2 C A (F n)).get B).get a b c:ℤ)) m=0:=by
 intro m hm B E a b c G
 have D:(λ n=>(((CL 2 C A (F n)).get B).get a b c:ℤ)) =
   λ n=>Gk C A (λ s x y z=>(((F n).get s).get x y z:ℤ)) B a b c:=by
  funext n;exact Im C A (F n) B E a b c (by omega)
 rw[D,L6];exact Lf C A _ k (H m hm) B a b c G
lemma Di{d m0 k:ℕ} (L:k<=4) (F H:ℕ->Fin 26->Xj Tet) (E:∀m,m0<=m->∀l:Fin 26,F (m+1) l=Vec26.add (CL 2 false false (F m l)) (H m l)) (K:∀m,m0<=m->∀l:Fin 26,∀A<26,∀a b c,a+b+c<=k -> DP d (λ n=>(((H n l).get A).get a b c:ℤ)) m=0) (D:∀l:Fin 26,∀A<26,∀a b c,a+b+c<=k -> DP d (λ n=>(((F n l).get A).get a b c:ℤ)) m0=0): ∀m,m0<=m->∀l:Fin 26,∀A<26,∀a b c,a+b+c<=k -> DP d (λ n=>(((F n l).get A).get a b c:ℤ)) m=0:=by
 intro m hm l A G a b c I
 exact K6 (d:=d) (m0:=m0) (k:=k)
  (λ n s x y z=>(((F n l).get s).get x y z:ℤ))
  (λ n s x y z=>(((H n l).get s).get x y z:ℤ))
  (λ n J s C x y z B=>by
   rw[E n J l,Xd _ _ C,Xg,Vt,
    Im false false (F n l) s C x y z (by omega)])
  (λ n J s C x y z B=>K n J l s C x y z B)
  (λ s C x y z B=>D l s C x y z B) m hm A G a b c I
def DW(u v:Xj Xk):Xj Xk :=
 Vec26.ofFn λ i=>(u.get i).add (v.get i)
lemma RE(F1 F2:Fin 26->Xj Tet): BU (λ l=>Vec26.add (F1 l) (F2 l))=DW (BU F1) (BU F2):=by
 apply Xe;intro B A;simp only[BU,DW,Xc _ A]
 have:(λ l=>(Vec26.add (F1 l) (F2 l)).get B)=λ l=>((F1 l).get B).add ((F2 l).get B):=by funext l;exact Xd _ _ A
 rw[this,Kh]
lemma RF(F1 F2:Fin 26->Xj Tet): CQ (λ l=>Vec26.add (F1 l) (F2 l))=DW (CQ F1) (CQ F2):=by
 apply Xe;intro B A;simp only[CQ,DW,Xc _ A]
 have:(λ l=>(Vec26.add (F1 l) (F2 l)).get B)=λ l=>((F1 l).get B).add ((F2 l).get B):=by funext l;exact Xd _ _ A
 rw[this,L1]
lemma IC:BU (λ _=>Vec26.zero)=Vec26.ofFn (λ _=>Tet5.zero):=by
 apply Xe;intro B A;simp only[BU,Xc _ A]
 have:(λ _:Fin 26=>(Vec26.zero:Xj Tet).get B)=λ _=>Tet.zero:=by funext _;exact Xf B A
 rw[this,LR]
def B9:ℕ->Fin 26->Xj Tet
 | 0=>λ _=>Vec26.zero
 | 1=>λ l=>FW 2 (Bx l.1) (Bw l.1) false false
 | m+2=>λ l=>CL 2 false false (B9 (m+1) l)
def CR(A:Bool):ℕ->Fin 26->Xj Tet
 | 0=>λ _=>Vec26.zero
 | 1=>λ l=>FW 2 (Bx l.1) (Bw l.1) true A
 | m+2=>λ l=>CL 2 false false (CR A (m+1) l)
def EP(A:Bool):ℕ->Fin 26->Xj Tet
 | 0=>λ _=>Vec26.zero
 | 1=>λ l=>FW 2 (Bx l.1) (Bw l.1) true A
 | m+2=>λ l=>CL 2 true A (B9 (m+1) l)
def EE:ℕ->Fin 26->Xj Tet
 | 0=>λ _=>Vec26.zero
 | 1=>λ _=>Vec26.zero
 | 2=>λ l=>CL 2 true false (CR false 1 l)
 | m+3=>λ l=>CL 2 false false (EE (m+2) l)
def Dw(B A:Bool):ℕ->Fin 26->Xj Tet
 | 0=>λ _=>Vec26.zero
 | 1=>λ _=>Vec26.zero
 | m+2=>λ l=>CL 2 true A (CR B (m+1) l)
def Dj(A:Bool):ℕ->Fin 26->Xj Tet
 | 0=>λ _=>Vec26.zero
 | 1=>λ _=>Vec26.zero
 | m+2=>λ l=>Vec26.add (CL 2 false false (Dj A (m+1) l))
  (CL 2 true A (B9 (m+1) l))
def DU(A:Bool):ℕ->Fin 26->Xj Tet
 | 0=>λ _=>Vec26.zero
 | 1=>λ _=>Vec26.zero
 | m+2=>λ l=>CL 2 false false (Dj A (m+1) l)
def Ee:ℕ->Fin 26->Xj Tet
 | 0=>λ _=>Vec26.zero
 | 1=>λ _=>Vec26.zero
 | 2=>λ _=>Vec26.zero
 | m+3=>λ l=>Vec26.add (CL 2 false false (Ee (m+2) l))
  (CL 2 true false (EP false (m+2) l))
def EB:ℕ->Fin 26->Xj Tet
 | 0=>λ _=>Vec26.zero
 | 1=>λ _=>Vec26.zero
 | m+2=>λ l=>CL 2 false false (Ee (m+1) l)
def Do(A:Bool):ℕ->Fin 26->Xj Tet
 | 0=>λ _=>Vec26.zero
 | 1=>λ _=>Vec26.zero
 | 2=>λ _=>Vec26.zero
 | m+3=>λ l=>Vec26.add (CL 2 false false (Do A (m+2) l))
  (CL 2 true true (CR A (m+2) l))
def DL(A:Bool):ℕ->Fin 26->Xj Tet
 | 0=>λ _=>Vec26.zero
 | 1=>λ _=>Vec26.zero
 | m+2=>λ l=>CL 2 false false (Do A (m+1) l)
def Eh:ℕ->Fin 26->Xj Tet
 | 0=>λ _=>Vec26.zero
 | 1=>λ _=>Vec26.zero
 | 2=>λ _=>Vec26.zero
 | 3=>λ _=>Vec26.zero
 | m+4=>λ l=>Vec26.add (CL 2 false false (Eh (m+3) l))
  (CL 2 true true (DU true (m+3) l))
def EA:ℕ->Fin 26->Xj Tet
 | 0=>λ _=>Vec26.zero
 | 1=>λ _=>Vec26.zero
 | m+2=>λ l=>CL 2 false false (Eh (m+1) l)
lemma Is(A:Bool) (m:ℕ) (hm:2<=m) (l:Fin 26): DU A (m+1) l=Vec26.add (CL 2 false false (DU A m l)) (CL 2 false false (CL 2 true A (B9 (m-1) l))):=by
 obtain⟨k,rfl⟩:=Vy hm
 rw[Vu 2 k,show k+2-1=k+1 by omega]
 simp only[DU,Dj,HR]
lemma Lj(m:ℕ) (hm:3<=m) (l:Fin 26): EB (m+1) l=Vec26.add (CL 2 false false (EB m l)) (CL 2 false false (CL 2 true false (EP false (m-1) l))):=by
 obtain⟨k,rfl⟩:=Vy hm
 rw[Vu 3 k,show k+3-1=k+2 by omega]
 simp only[EB,Ee,HR]
lemma IK(A:Bool) (m:ℕ) (hm:3<=m) (l:Fin 26): DL A (m+1) l=Vec26.add (CL 2 false false (DL A m l)) (CL 2 false false (CL 2 true true (CR A (m-1) l))):=by
 obtain⟨k,rfl⟩:=Vy hm
 rw[Vu 3 k,show k+3-1=k+2 by omega]
 simp only[DL,Do,HR]
lemma MG(m:ℕ) (hm:4<=m) (l:Fin 26): EA (m+1) l=Vec26.add (CL 2 false false (EA m l)) (CL 2 false false (CL 2 true true (DU true (m-1) l))):=by
 obtain⟨k,rfl⟩:=Vy hm
 rw[Vu 4 k,show k+4-1=k+3 by omega]
 simp only[EA,Eh,HR]
lemma Eb(A:List (Bool×Bool)) (B:1<=A.length) (H:A.length<=9) (l:Fin 26) (C:ℕ) (E:C<26) (a b c:ℕ) (F:a+b+c<=4): ((C4 2 (Bx l.1) (Bw l.1) A).get C).get a b c<=20854:=by
 have I:=E0 l.1 l.isLt;have J:=KD 2 ⟨Bx l.1,I.2.1⟩ ⟨Bw l.1,I.2.2.1⟩ A B C E a b c 4 (VM 4) F
 have D : ∑j∈Finset.range 5,Wo (3*A.length) j <=
   ∑j∈Finset.range 5,Wo 27 j :=
  Finset.sum_le_sum λ j _=>Nat.choose_le_choose j (by omega)
 have G : ∑j∈Finset.range 5,Wo 27 j=20854:=by decide
 exact Wh J (Wh D (le_of_eq G))
lemma Fh(l:Fin 26) (s:List (Bool×Bool)) (C:s ≠ []) (B A:Bool): C4 2 (Bx l.1) (Bw l.1) (s++[(B,A)]) = CL 2 B A (C4 2 (Bx l.1) (Bw l.1) s):=by cases s with | nil=>exact absurd rfl C | cons _ _=>simp[C4,W5]
lemma Ef(m:ℕ) (hm:1<=m) (l:Fin 26): B9 m l=C4 2 (Bx l.1) (Bw l.1) (List.replicate m (false,false)):=by
 induction m,hm using Wv with
 | base=>rfl
 | succ m hm ih =>
  rw[Us,Fh l _ (by simp;omega),<-ih]
  rcases m with _ | m
  · omega
  · rfl
lemma Fu(A:Bool) (m:ℕ) (hm:1<=m) (l:Fin 26): CR A m l=C4 2 (Bx l.1) (Bw l.1) ((true,A):: List.replicate (m-1) (false,false)):=by
 induction m,hm using Wv with
 | base=>rfl
 | succ m hm ih =>
  have B:(true,A):: List.replicate (m+1-1) (false,false) =
     ((true,A):: List.replicate (m-1) (false,false))++[(false,false)]:=by
    rw[show m+1-1=(m-1)+1 by omega,Us];rfl
  rw[B,Fh l _ (by simp),<-ih]
  rcases m with _ | m
  · omega
  · rfl
lemma JS(A:Bool) (m:ℕ) (hm:2<=m) (l:Fin 26): EP A m l=C4 2 (Bx l.1) (Bw l.1) (List.replicate (m-1) (false,false)++[(true,A)]):=by
 obtain⟨k,rfl⟩:=Vy hm
 rw[Vu 2 k,show k+2-1=k+1 by omega]
 simp only[EP];rw[Ef (k+1) (by omega) l,<-Fh l _ (by simp)]
lemma JJ(m:ℕ) (hm:2<=m) (l:Fin 26): EE m l=C4 2 (Bx l.1) (Bw l.1) ((true,false):: (true,false):: List.replicate (m-2) (false,false)):=by
 induction m,hm using Wv with
 | base=>rfl
 | succ m hm ih =>
  have A:(true,false):: (true,false):: List.replicate (m+1-2) (false,false) =
     ((true,false):: (true,false):: List.replicate (m-2) (false,false))++[(false,false)]:=by
    rw[show m+1-2=(m-2)+1 by omega,Us];rfl
  rw[A,Fh l _ (by simp),<-ih]
  rcases m with _ | _ | m
  · omega
  · omega
  · rfl
lemma Lk(A B:Bool) (m:ℕ) (hm:2<=m) (l:Fin 26): Dw A B m l=C4 2 (Bx l.1) (Bw l.1) (((true,A):: List.replicate (m-2) (false,false))++[(true,B)]):=by
 obtain⟨k,rfl⟩:=Vy hm
 simp only[Vu 2 k,Dw,show k+2-2=k by omega]
 rw[Fu A (k+1) (by omega) l]
 simp[C4,W5]
def CJ:List (Xj Tet)->Xj Tet
 | []=>Vec26.zero
 | v :: vs=>Vec26.add v (CJ vs)
lemma Ga(B C:List (Xj Tet)): CJ (B++C)=Vec26.add (CJ B) (CJ C):=by
 induction B with
 | nil =>
  apply Xe;intro i A;simp only[List.nil_append,CJ,Xd _ _ A,Xf _ A];apply Xi;intro a b c _;rw[Xg,Xh,VV]
 | cons a as ih =>
  simp only[Xa,CJ,ih];apply Xe;intro i A;simp only[Xd _ _ A];apply Xi;intro x y z _;simp only[Xg];omega
lemma Et(B:Fin 3) (C A:Bool) (L:List (Xj Tet)): CL B C A (CJ L)=CJ (L.map (CL B C A)):=by
 induction L with
 | nil=>simp[CJ,EU]
 | cons a as ih=>simp[CJ,HR,ih]
lemma Dy(A:Bool) (m:ℕ) (hm:2<=m) (l:Fin 26): DU A m l=CJ ((List.range (m-2)).map λ j => C4 2 (Bx l.1) (Bw l.1) (List.replicate (j+1) (false,false)++[(true,A)]++List.replicate (m-2-j) (false,false))):=by
 have C:∀k,1<=k ->
   Dj A k l=CJ ((List.range (k-1)).map λ j =>
     C4 2 (Bx l.1) (Bw l.1)
       (List.replicate (j+1) (false,false)++[(true,A)]++List.replicate (k-2-j) (false,false))):=by
  intro k H;induction k,H using Wv with
  | base=>simp[Dj,CJ]
  | succ n hn ih =>
   have D:Dj A (n+1) l =
       Vec26.add (CL 2 false false (Dj A n l)) (CL 2 true A (B9 n l)):=by
     rcases n with _ | n
     · omega
     · rfl
   rw[D,ih,Et,Ef n hn l]
   rw[show n+1-1=(n-1)+1 by omega,Ww,XM,Xb,
     Ga,Up]
   congr 1
   · congr 1;apply Uv;intro j E;have G:j < n-1:=List.mem_range.mp E;dsimp only[Function.comp_apply];rw[<-Fh l _ (by simp)]
     congr 1;simp only[Uy,show n+1-2-j=(n-2-j)+1 by omega,Us]
   · simp only[CJ]
     have B:∀v:Xj Tet,Vec26.add v Vec26.zero=v:=λ v=>by
       apply Xe;intro i F;rw[Xd _ _ F,Xf _ F];apply Xi;intro a b c _;rw[Xg,Xh,VU]
     rw[B,<-Fh l _ (by simp;omega)]
     congr 1;simp[show n-1+1=n by omega]
 obtain⟨k,rfl⟩:=Vy hm
 simp only[Vu 2 k,DU];rw[C (k+1) (by omega),Et,Up]
 simp only[Vx];congr 1;apply Uv;intro j E;have G:j < k:=by simp only[Wy]at E;omega
 dsimp only[Function.comp_apply];rw[<-Fh l _ (by simp)]
 congr 1;simp only[Uy,show k-j=(k+1-2-j)+1 by omega,Us]
def ID:Xj Xk:=Vec26.ofFn (λ _=>Tet5.zero)
def H3:=Ps
def G0:=Cb H3
def GO:=Cb G0
def Gf:=Cb GO
def G2:=Cb Gf
def JK:=Cb G2
def J8:=Cb JK
def Mv:=Cb J8
def Q2:=Cb Mv
def H4:=Pv
def G3:=Du H4
def HV:=Du G3
def HW:=Du HV
def HX:=Du HW
def Ia:=Du HX
def LB:=Du Ia
def Oa:=Du LB
def Q3:=Du Oa
def Jb:=Pt
def KL:=Cb Jb
def IE:=Cb KL
def Ho:=Cb IE
def It:=Cb Ho
def KM:=Cb It
def Ra:=Cb KM
def KN:=Pw
def P8:=Du KN
def P9:=Du P8
def QA:=Du P9
def QB:=Du QA
def QC:=Du QB
def Rb:=Du QC
def KO:=Pu
def Iu:=Cb KO
def HT:=Cb Iu
def G4:=Cb HT
def IF:=Cb G4
def Iv:=Cb IF
def Rc:=Cb Iv
def KP:=Px
def Rd:=Du KP
def QD:=Du Rd
def QE:=Du QD
def QF:=Du QE
def QG:=Du QF
def Re:=Du QG
def Rf:=HI H4
def Rg:=HI G3
def Rh:=HI HV
def Ri:=HI HW
def Rj:=HI HX
def Rk:=HI Ia
def Rl:=Fg H4
def Rm:=Fg G3
def Rn:=Fg HV
def Ro:=Fg HW
def Rp:=Fg HX
def Rq:=Fg Ia
def QH:=D1 Jb
def QI:=Cb QH
def LC:=Cb QI
def LD:=Cb LC
def OB:=Cb LD
def Rr:=Cb OB
def Ou:=D1 KL
def Ov:=D1 IE
def Ow:=D1 Ho
def Ox:=D1 It
def Oy:=D1 KM
def Oz:=D1 Iu
def O0:=D1 HT
def O1:=D1 G4
def O2:=D1 IF
def O3:=D1 Iv
def O4:=D8 KL
def O5:=D8 IE
def O6:=D8 Ho
def O7:=D8 It
def O8:=D8 KM
def O9:=D8 Iu
def PA:=D8 HT
def PB:=D8 G4
def PC:=D8 IF
def PD:=D8 Iv
def MI:=D1 H3
def MJ:=DW (Cb MI) (D1 G0)
def MK:=DW (Cb MJ) (D1 GO)
def ML:=DW (Cb MK) (D1 Gf)
def PE:=DW (Cb ML) (D1 G2)
def QJ:=Cb MI
def KQ:=Cb MJ
def KR:=Cb MK
def KS:=Cb ML
def Nd:=Cb PE
def MM:=D8 H3
def MO:=DW (Cb MM) (D8 G0)
def MP:=DW (Cb MO) (D8 GO)
def MQ:=DW (Cb MP) (D8 Gf)
def PF:=DW (Cb MQ) (D8 G2)
def KT:=Cb MM
def Hp:=Cb MO
def Hq:=Cb MP
def KU:=Cb MQ
def LS:=Cb PF
def MR:=Fg H4
def MS:=DW (Du MR) (Fg G3)
def MU:=DW (Du MS) (Fg HV)
def MW:=DW (Du MU) (Fg HW)
def PG:=DW (Du MW) (Fg HX)
def QK:=Du MR
def QL:=Du MS
def QM:=Du MU
def QN:=Du MW
def QO:=Du PG
def LT:=D1 (D1 H3)
def LU:=DW (Cb LT) (D1 (D1 G0))
def LV:=DW (Cb LU) (D1 (D1 GO))
def OC:=DW (Cb LV) (D1 (D1 Gf))
def Km:=ID
def Jc:=Cb LT
def Jd:=Cb LU
def Je:=Cb LV
def MX:=Cb OC
def Kp:=D8 KL
def Kq:=DW (Cb Kp) (D8 IE)
def Kr:=DW (Cb Kq) (D8 Ho)
def NG:=DW (Cb Kr) (D8 It)
def Jz:=ID
def Iw:=Cb Kp
def Ix:=Cb Kq
def J0:=Cb Kr
def OD:=Cb NG
def Ks:=D8 Iu
def Kt:=DW (Cb Ks) (D8 HT)
def Ku:=DW (Cb Kt) (D8 G4)
def NI:=DW (Cb Ku) (D8 IF)
def J1:=ID
def Iy:=Cb Ks
def Iz:=Cb Kt
def LW:=Cb Ku
def OE:=Cb NI
def LX:=D8 KT
def LY:=DW (Cb LX) (D8 Hp)
def OF:=DW (Cb LY) (D8 Hq)
def Kn:=ID
def Hr:=ID
def Jf:=Cb LX
def MY:=Cb LY
def MZ:=Cb OF
lemma Cn : EX 0 G0 GO=true/\EX 1 G0 GO=true /\ Ek 2 GO Gf G2=true /\ Ek 3 Gf G2 JK=true /\ HN 4 G2 JK J8 Mv=true /\ EX 0 IE Ho=true/\EX 1 IE Ho=true /\ Ek 2 IE Ho It=true/\Ek 3 Ho It KM=true /\ EX 0 HT G4=true/\EX 1 HT G4=true /\ EX 2 HT G4=true/\Ek 3 G4 IF Iv=true /\ EX 0 LC LD=true/\EX 1 LC LD=true /\ Ek 2 LC LD OB=true /\ Ek 0 KQ KR KS=true/\Ek 1 KQ KR KS=true /\ HN 2 KQ KR KS Nd=true /\ EX 0 Hp Hq=true/\Ek 1 KT Hp Hq=true /\ Ek 2 Hp Hq KU=true/\HN 3 Hp Hq KU LS=true /\ Ek 0 Jc Jd Je=true/\Ek 1 Jc Jd Je=true /\ HN 2 Jc Jd Je MX=true /\ EX 0 Iw Ix=true/\Ek 1 Iw Ix J0=true /\ Ek 2 Iw Ix J0=true /\ EX 0 Iy Iz=true/\EX 1 Iy Iz=true /\ Ek 2 Iy Iz LW=true /\ EX 0 Hr Jf=true/\EX 1 Hr Jf=true /\ HN 2 Hr Jf MY MZ=true /\ Ek 2 (D1 G0) (D1 GO) (D1 Gf)=true:=by decide +kernel
abbrev G5(d m k:ℕ) (F:ℕ->Fin 26->Xj Tet):=∀l:Fin 26,∀sid<26,∀a b c,a+b+c<=k->DP d (λ n=>(((F n l).get sid).get a b c:ℤ)) m=0
lemma Fr(v:Xj Tet):Vec26.add Vec26.zero v=v:=by apply Xe;intro i A;rw[Xd _ _ A,Xf _ A];apply Xi;intro a b c _;rw[Xg,Xh,VV]
lemma EW{F G:Fin 26->Xj Tet} {P Q:Xj Xk} (C:F=λ l=>CL 2 false false (G l)) (A:BU G=P) (B:Q=Cb P): BU F=Q:=by rw[C,B,<-A,Ny]
lemma G7{F G:Fin 26->Xj Tet} {P Q:Xj Xk} (C:F=λ l=>CL 2 true false (G l)) (A:BU G=P) (B:Q=D1 P): BU F=Q:=by rw[C,B,<-A,Nz]
lemma HE{F G:Fin 26->Xj Tet} {P Q:Xj Xk} (C:F=λ l=>CL 2 true true (G l)) (A:BU G=P) (B:Q=D8 P): BU F=Q:=by rw[C,B,<-A,N1]
lemma Gn{F G:Fin 26->Xj Tet} {P Q:Xj Xk} (C:F=λ l=>CL 2 false false (G l)) (A:CQ G=P) (B:Q=Du P): CQ F=Q:=by rw[C,B,<-A,N2]
lemma Q4{F G:Fin 26->Xj Tet} {P Q:Xj Xk} (C:F=λ l=>CL 2 true false (G l)) (A:CQ G=P) (B:Q=HI P): CQ F=Q:=by rw[C,B,<-A,N3]
lemma Ma{F G:Fin 26->Xj Tet} {P Q:Xj Xk} (C:F=λ l=>CL 2 true true (G l)) (A:CQ G=P) (B:Q=Fg P): CQ F=Q:=by rw[C,B,<-A,N4]
lemma HP{F A B:Fin 26->Xj Tet} {P Q R:Xj Xk} (G:F=λ l=>Vec26.add (A l) (B l)) (C:BU A=P) (E:BU B=Q) (D:R=Vec26.ofFn λ i=>(P.get i).add (Q.get i)):BU F=R:=by rw[G,D,<-C,<-E];exact RE A B
lemma RG{F A B:Fin 26->Xj Tet} {P Q R:Xj Xk} (G:F=λ l=>Vec26.add (A l) (B l)) (C:CQ A=P) (E:CQ B=Q) (D:R=Vec26.ofFn λ i=>(P.get i).add (Q.get i)):CQ F=R:=by rw[G,D,<-C,<-E];exact RF A B
lemma El : BU (B9 1)=H3/\BU (B9 2)=G0/\BU (B9 3)=GO /\ BU (B9 4)=Gf/\BU (B9 5)=G2/\BU (B9 6)=JK /\ BU (B9 7)=J8/\BU (B9 8)=Mv/\BU (B9 9)=Q2:=by
 have G:BU (B9 1)=H3:=by rw[H3,show B9 1=λ l=>FW 2 (Bx l.1) (Bw l.1) false false from rfl];exact Qi.symm
 have E:=EW (F:=B9 2) rfl G rfl;have I:=EW (F:=B9 3) rfl E rfl;have H:=EW (F:=B9 4) rfl I rfl;have D:=EW (F:=B9 5) rfl H rfl;have C:=EW (F:=B9 6) rfl D rfl;have B:=EW (F:=B9 7) rfl C rfl;have A:=EW (F:=B9 8) rfl B rfl;have J:=EW (F:=B9 9) rfl A rfl;exact⟨G,E,I,H,D,C,B,A,J⟩
lemma GP : CQ (B9 1)=H4/\CQ (B9 2)=G3/\CQ (B9 3)=HV /\ CQ (B9 4)=HW/\CQ (B9 5)=HX/\CQ (B9 6)=Ia /\ CQ (B9 7)=LB/\CQ (B9 8)=Oa/\CQ (B9 9)=Q3:=by
 have G:CQ (B9 1)=H4:=by rw[H4,show B9 1=λ l=>FW 2 (Bx l.1) (Bw l.1) false false from rfl];exact Ql.symm
 have E:=Gn (F:=B9 2) rfl G rfl;have I:=Gn (F:=B9 3) rfl E rfl;have H:=Gn (F:=B9 4) rfl I rfl;have D:=Gn (F:=B9 5) rfl H rfl;have C:=Gn (F:=B9 6) rfl D rfl;have B:=Gn (F:=B9 7) rfl C rfl;have A:=Gn (F:=B9 8) rfl B rfl;have J:=Gn (F:=B9 9) rfl A rfl;exact⟨G,E,I,H,D,C,B,A,J⟩
lemma Fi : BU (CR false 1)=Jb/\BU (CR false 2)=KL/\BU (CR false 3)=IE /\ BU (CR false 4)=Ho/\BU (CR false 5)=It/\BU (CR false 6)=KM /\ BU (CR false 7)=Ra:=by
 have B:BU (CR false 1)=Jb:=by rw[Jb,show CR false 1=λ l=>FW 2 (Bx l.1) (Bw l.1) true false from rfl];exact Qj.symm
 have A:=EW (F:=CR false 2) rfl B rfl;have D:=EW (F:=CR false 3) rfl A rfl;have E:=EW (F:=CR false 4) rfl D rfl;have G:=EW (F:=CR false 5) rfl E rfl;have C:=EW (F:=CR false 6) rfl G rfl;have H:=EW (F:=CR false 7) rfl C rfl;exact⟨B,A,D,E,G,C,H⟩
lemma Mb : CQ (CR false 1)=KN/\CQ (CR false 2)=P8/\CQ (CR false 3)=P9 /\ CQ (CR false 4)=QA/\CQ (CR false 5)=QB/\CQ (CR false 6)=QC /\ CQ (CR false 7)=Rb:=by
 have B:CQ (CR false 1)=KN:=by rw[KN,show CR false 1=λ l=>FW 2 (Bx l.1) (Bw l.1) true false from rfl];exact Qm.symm
 have A:=Gn (F:=CR false 2) rfl B rfl;have D:=Gn (F:=CR false 3) rfl A rfl;have E:=Gn (F:=CR false 4) rfl D rfl;have G:=Gn (F:=CR false 5) rfl E rfl;have C:=Gn (F:=CR false 6) rfl G rfl;have H:=Gn (F:=CR false 7) rfl C rfl;exact⟨B,A,D,E,G,C,H⟩
lemma GY : BU (CR true 1)=KO/\BU (CR true 2)=Iu/\BU (CR true 3)=HT /\ BU (CR true 4)=G4/\BU (CR true 5)=IF/\BU (CR true 6)=Iv /\ BU (CR true 7)=Rc:=by
 have B:BU (CR true 1)=KO:=by rw[KO,show CR true 1=λ l=>FW 2 (Bx l.1) (Bw l.1) true true from rfl];exact Qk.symm
 have A:=EW (F:=CR true 2) rfl B rfl;have D:=EW (F:=CR true 3) rfl A rfl;have E:=EW (F:=CR true 4) rfl D rfl;have G:=EW (F:=CR true 5) rfl E rfl;have C:=EW (F:=CR true 6) rfl G rfl;have H:=EW (F:=CR true 7) rfl C rfl;exact⟨B,A,D,E,G,C,H⟩
lemma Mc : CQ (CR true 1)=KP/\CQ (CR true 2)=Rd/\CQ (CR true 3)=QD /\ CQ (CR true 4)=QE/\CQ (CR true 5)=QF/\CQ (CR true 6)=QG /\ CQ (CR true 7)=Re:=by
 have B:CQ (CR true 1)=KP:=by rw[KP,show CR true 1=λ l=>FW 2 (Bx l.1) (Bw l.1) true true from rfl];exact Qn.symm
 have A:=Gn (F:=CR true 2) rfl B rfl;have D:=Gn (F:=CR true 3) rfl A rfl;have E:=Gn (F:=CR true 4) rfl D rfl;have G:=Gn (F:=CR true 5) rfl E rfl;have C:=Gn (F:=CR true 6) rfl G rfl;have H:=Gn (F:=CR true 7) rfl C rfl;exact⟨B,A,D,E,G,C,H⟩
lemma Qq : (CQ (EP false 2)=Rf/\CQ (EP false 3)=Rg/\CQ (EP false 4)=Rh /\ CQ (EP false 5)=Ri/\CQ (EP false 6)=Rj/\CQ (EP false 7)=Rk) /\ (CQ (EP true 2)=Rl/\CQ (EP true 3)=Rm/\CQ (EP true 4)=Rn /\ CQ (EP true 5)=Ro/\CQ (EP true 6)=Rp/\CQ (EP true 7)=Rq):=by
 rcases GP with⟨B,A,D,E,F,C,_,_,_⟩
 exact⟨⟨Q4 rfl B rfl,Q4 rfl A rfl,Q4 rfl D rfl,Q4 rfl E rfl,Q4 rfl F rfl,Q4 rfl C rfl⟩,
    ⟨Ma rfl B rfl,Ma rfl A rfl,Ma rfl D rfl,Ma rfl E rfl,Ma rfl F rfl,Ma rfl C rfl⟩⟩
lemma KV : BU (EE 2)=QH/\BU (EE 3)=QI/\BU (EE 4)=LC /\ BU (EE 5)=LD/\BU (EE 6)=OB/\BU (EE 7)=Rr:=by have A:=G7 (F:=EE 2) rfl Fi.1 rfl;have C:=EW (F:=EE 3) rfl A rfl;have D:=EW (F:=EE 4) rfl C rfl;have E:=EW (F:=EE 5) rfl D rfl;have B:=EW (F:=EE 6) rfl E rfl;have G:=EW (F:=EE 7) rfl B rfl;exact⟨A,C,D,E,B,G⟩
lemma PW : (BU (Dw false false 3)=Ou/\BU (Dw false false 4)=Ov /\ BU (Dw false false 5)=Ow/\BU (Dw false false 6)=Ox/\BU (Dw false false 7)=Oy) /\ (BU (Dw true false 3)=Oz/\BU (Dw true false 4)=O0 /\ BU (Dw true false 5)=O1/\BU (Dw true false 6)=O2/\BU (Dw true false 7)=O3) /\ (BU (Dw false true 3)=O4/\BU (Dw false true 4)=O5 /\ BU (Dw false true 5)=O6/\BU (Dw false true 6)=O7/\BU (Dw false true 7)=O8) /\ (BU (Dw true true 3)=O9/\BU (Dw true true 4)=PA /\ BU (Dw true true 5)=PB/\BU (Dw true true 6)=PC/\BU (Dw true true 7)=PD):=by
 rcases Fi with⟨_,D,H,a4,C,E,_⟩;rcases GY with⟨_,B,A,F,G,I,_⟩
 exact⟨⟨G7 rfl D rfl,G7 rfl H rfl,G7 rfl a4 rfl,G7 rfl C rfl,G7 rfl E rfl⟩,
    ⟨G7 rfl B rfl,G7 rfl A rfl,G7 rfl F rfl,G7 rfl G rfl,G7 rfl I rfl⟩,
    ⟨HE rfl D rfl,HE rfl H rfl,HE rfl a4 rfl,HE rfl C rfl,HE rfl E rfl⟩,
    ⟨HE rfl B rfl,HE rfl A rfl,HE rfl F rfl,HE rfl G rfl,HE rfl I rfl⟩⟩
lemma JL : BU (DU false 3)=QJ/\BU (DU false 4)=KQ /\ BU (DU false 5)=KR/\BU (DU false 6)=KS/\BU (DU false 7)=Nd:=by
 rcases El with⟨H,F,J,I,E,_,_,_,_⟩;have A:BU (Dj false 2)=MI:=G7 (by funext l;simp[Dj,EU,Fr]) H rfl
 have C:BU (Dj false 3)=MJ:=HP rfl (EW rfl A rfl) (G7 rfl F rfl) rfl;have D:BU (Dj false 4)=MK:=HP rfl (EW rfl C rfl) (G7 rfl J rfl) rfl;have B:BU (Dj false 5)=ML:=HP rfl (EW rfl D rfl) (G7 rfl I rfl) rfl;have G:BU (Dj false 6)=PE:=HP rfl (EW rfl B rfl) (G7 rfl E rfl) rfl;exact⟨EW rfl A rfl,EW rfl C rfl,EW rfl D rfl,EW rfl B rfl,EW rfl G rfl⟩
lemma GQ : BU (DU true 3)=KT/\BU (DU true 4)=Hp /\ BU (DU true 5)=Hq/\BU (DU true 6)=KU/\BU (DU true 7)=LS:=by
 rcases El with⟨H,F,J,I,E,_,_,_,_⟩;have A:BU (Dj true 2)=MM:=HE (by funext l;simp[Dj,EU,Fr]) H rfl
 have C:BU (Dj true 3)=MO:=HP rfl (EW rfl A rfl) (HE rfl F rfl) rfl;have D:BU (Dj true 4)=MP:=HP rfl (EW rfl C rfl) (HE rfl J rfl) rfl;have B:BU (Dj true 5)=MQ:=HP rfl (EW rfl D rfl) (HE rfl I rfl) rfl;have G:BU (Dj true 6)=PF:=HP rfl (EW rfl B rfl) (HE rfl E rfl) rfl;exact⟨EW rfl A rfl,EW rfl C rfl,EW rfl D rfl,EW rfl B rfl,EW rfl G rfl⟩
lemma Ob : CQ (DU true 3)=QK/\CQ (DU true 4)=QL /\ CQ (DU true 5)=QM/\CQ (DU true 6)=QN/\CQ (DU true 7)=QO:=by
 rcases GP with⟨H,F,J,I,E,_,_,_,_⟩;have A:CQ (Dj true 2)=MR:=Ma (by funext l;simp[Dj,EU,Fr]) H rfl
 have C:CQ (Dj true 3)=MS:=RG rfl (Gn rfl A rfl) (Ma rfl F rfl) rfl;have D:CQ (Dj true 4)=MU:=RG rfl (Gn rfl C rfl) (Ma rfl J rfl) rfl;have B:CQ (Dj true 5)=MW:=RG rfl (Gn rfl D rfl) (Ma rfl I rfl) rfl;have G:CQ (Dj true 6)=PG:=RG rfl (Gn rfl B rfl) (Ma rfl E rfl) rfl;exact⟨Gn rfl A rfl,Gn rfl C rfl,Gn rfl D rfl,Gn rfl B rfl,Gn rfl G rfl⟩
lemma I0 : BU (EB 3)=Km/\BU (EB 4)=Jc /\ BU (EB 5)=Jd/\BU (EB 6)=Je/\BU (EB 7)=MX:=by
 rcases El with⟨G,E,I,H,_,_,_,_,_⟩;have B:BU (Ee 3)=LT:=G7 (by funext l;simp[Ee,EP,EU,Fr]) (G7 rfl G rfl) rfl
 have C:BU (Ee 4)=LU:=HP rfl (EW rfl B rfl) (G7 rfl (G7 rfl E rfl) rfl) rfl;have A:BU (Ee 5)=LV:=HP rfl (EW rfl C rfl) (G7 rfl (G7 rfl I rfl) rfl) rfl;have F:BU (Ee 6)=OC:=HP rfl (EW rfl A rfl) (G7 rfl (G7 rfl H rfl) rfl) rfl
 have D:BU (EB 3)=Km:=by rw[show EB 3=λ _=>Vec26.zero by funext l;simp[EB,Ee,EU],Km,ID,IC]
 exact⟨D,EW rfl B rfl,EW rfl C rfl,EW rfl A rfl,EW rfl F rfl⟩
lemma Go : (BU (DL false 3)=Jz/\BU (DL false 4)=Iw /\ BU (DL false 5)=Ix/\BU (DL false 6)=J0/\BU (DL false 7)=OD) /\ (BU (DL true 3)=J1/\BU (DL true 4)=Iy /\ BU (DL true 5)=Iz/\BU (DL true 6)=LW/\BU (DL true 7)=OE):=by
 rcases Fi with⟨_,O,Q,a4,M,_,_⟩;rcases GY with⟨_,J,I,L,P,_,_⟩;have B:BU (Do false 3)=Kp:=HE (by funext l;simp[Do,EU,Fr]) O rfl
 have E:BU (Do false 4)=Kq:=HP rfl (EW rfl B rfl) (HE rfl Q rfl) rfl;have A:BU (Do false 5)=Kr:=HP rfl (EW rfl E rfl) (HE rfl a4 rfl) rfl;have N:BU (Do false 6)=NG:=HP rfl (EW rfl A rfl) (HE rfl M rfl) rfl;have D:BU (Do true 3)=Ks:=HE (by funext l;simp[Do,EU,Fr]) J rfl
 have F:BU (Do true 4)=Kt:=HP rfl (EW rfl D rfl) (HE rfl I rfl) rfl;have C:BU (Do true 5)=Ku:=HP rfl (EW rfl F rfl) (HE rfl L rfl) rfl;have K:BU (Do true 6)=NI:=HP rfl (EW rfl C rfl) (HE rfl P rfl) rfl
 have G:BU (DL false 3)=Jz:=by rw[show DL false 3=λ _=>Vec26.zero by funext l;simp[DL,Do,EU],Jz,ID,IC]
 have H:BU (DL true 3)=J1:=by rw[show DL true 3=λ _=>Vec26.zero by funext l;simp[DL,Do,EU],J1,ID,IC]
 exact⟨⟨G,EW rfl B rfl,EW rfl E rfl,EW rfl A rfl,EW rfl N rfl⟩,
    ⟨H,EW rfl D rfl,EW rfl F rfl,EW rfl C rfl,EW rfl K rfl⟩⟩
lemma I1 : BU (EA 3)=Kn/\BU (EA 4)=Hr /\ BU (EA 5)=Jf/\BU (EA 6)=MY/\BU (EA 7)=MZ:=by
 rcases GQ with⟨G,F,H,_,_⟩;have B:BU (Eh 4)=LX:=HE (by funext l;simp[Eh,EU,Fr]) G rfl
 have A:BU (Eh 5)=LY:=HP rfl (EW rfl B rfl) (HE rfl F rfl) rfl;have E:BU (Eh 6)=OF:=HP rfl (EW rfl A rfl) (HE rfl H rfl) rfl
 have D:BU (EA 3)=Kn:=by rw[show EA 3=λ _=>Vec26.zero by funext l;simp[EA,Eh,EU],Kn,ID,IC]
 have C:BU (EA 4)=Hr:=by rw[show EA 4=λ _=>Vec26.zero by funext l;simp[EA,Eh,EU],Hr,ID,IC]
 exact⟨D,C,EW rfl B rfl,EW rfl A rfl,EW rfl E rfl⟩
lemma J2(n:ℕ) (D:1<=n) (E:n<=9) (l:Fin 26) (A:ℕ) (C:A<26) (a b c:ℕ) (B:a+b+c<=4):((B9 n l).get A).get a b c<=20854:=by rw[Ef n D l];exact Eb _ (by simp only[U6];omega) (by simp only[U6];omega) l A C a b c B
lemma LE(A:Bool) (n:ℕ) (E:1<=n) (F:n<=9) (l:Fin 26) (B:ℕ) (D:B<26) (a b c:ℕ) (C:a+b+c<=4):((CR A n l).get B).get a b c<=20854:=by rw[Fu A n E l];exact Eb _ (by simp only[U7,U6];omega) (by simp only[U7,U6];omega) l B D a b c C
lemma QP(n:ℕ) (D:2<=n) (E:n<=9) (l:Fin 26) (A:ℕ) (C:A<26) (a b c:ℕ) (B:a+b+c<=4):((EE n l).get A).get a b c<=20854:=by rw[JJ n D l];exact Eb _ (by simp only[U7,U6];omega) (by simp only[U7,U6];omega) l A C a b c B
lemma Gb(L:List (Xj Tet)) (B:ℕ) (E:∀v∈L,∀A<26,∀a b c,a+b+c<=4->(v.get A).get a b c<=B) (A:ℕ) (C:A<26) (a b c:ℕ) (D:a+b+c<=4): ((CJ L).get A).get a b c<=L.length*B:=by
 induction L with
 | nil=>simp[CJ,Xf _ C,Xh]
 | cons v vs ih =>
  simp only[CJ,Xd _ _ C,Xg,U7];have H:=E v Uu A C a b c D;have G:=ih (λ w F=>E w (Ut _ F));nlinarith
lemma Jg(A:Bool) (n:ℕ) (F:2<=n) (J:n<=7) (l:Fin 26) (B:ℕ) (C:B<26) (a b c:ℕ) (E:a+b+c<=4):((DU A n l).get B).get a b c<=5*20854:=by
 rw[Dy A n F l]
 refine Wh (Gb _ 20854 (λ v H s G x y z D=>by
  rcases List.mem_map.mp H with⟨j,I,rfl⟩;have:=List.mem_range.mp I
  refine Eb _ ?_ ?_ l s G x y z D <;>
   (simp only[U5,U6,U7,U8];omega)) B C a b c E) ?_
 simp only[U1,U2];omega
lemma J3(L:List (Xj Tet)) (B:ℕ) (C:∀v∈L,∀r:Fin 26,∀a b c,a+b+c<=4->(B3 v (Bx r.1) (Bw r.1)).get a b c<=B) (r:Fin 26) (a b c:ℕ) (A:a+b+c<=4): (B3 (CJ L) (Bx r.1) (Bw r.1)).get a b c<=L.length*B:=by
 induction L with
 | nil=>simp[CJ,Hx,Xh]
 | cons v vs ih =>
  simp only[CJ,IH,Xg,U7];have F:=C v Uu r a b c A;have E:=ih (λ w D=>C w (Ut _ D));nlinarith
lemma EQ(l:Fin 26) (s:List (Bool×Bool)) (C:s ≠ []) (B A:Bool): CL 2 B A (C4 2 (Bx l.1) (Bw l.1) s) = C4 2 (Bx l.1) (Bw l.1) (s++[(B,A)]):=by cases s with | nil=>exact absurd rfl C | cons _ _=>simp[C4,W5]
lemma Fc(v:Xj Tet):Vec26.add v Vec26.zero=v:=by apply Xe;intro i A;rw[Xd _ _ A,Xf _ A];apply Xi;intro a b c _;rw[Xg,Xh,VU]
lemma HQ(m:ℕ) (hm:3<=m) (l:Fin 26): EB m l=CJ ((List.range (m-3)).map λ j => C4 2 (Bx l.1) (Bw l.1) (List.replicate (j+1) (false,false)++[(true,false),(true,false)]++List.replicate (m-3-j) (false,false))):=by
 have A:∀k,2<=k ->
   Ee k l=CJ ((List.range (k-2)).map λ j =>
     C4 2 (Bx l.1) (Bw l.1)
      (List.replicate (j+1) (false,false)++[(true,false),(true,false)]++List.replicate (k-3-j) (false,false))):=by
  intro k D;induction k,D using Wv with
  | base=>simp[Ee,CJ]
  | succ n hn ih =>
   have C:Ee (n+1) l=Vec26.add (CL 2 false false (Ee n l)) (CL 2 true false (EP false n l)):=by match n with | 0 | 1=>omega | _+2=>rfl
   rw[C,ih,Et,JS false n hn l,show n+1-2=(n-2)+1 by omega,
     Ww,XM,Xb,Ga,Up]
   congr 1
   · congr 1;apply Uv;intro j B;have:=List.mem_range.mp B;dsimp only[Function.comp_apply];rw[EQ l _ (by simp)]
     congr 1;simp only[Uy,show n+1-3-j=(n-3-j)+1 by omega,Us]
   · simp only[CJ,Fc];rw[EQ l _ (by simp)];congr 1;simp[show n-2+1=n-1 by omega]
 obtain⟨k,rfl⟩:=Vy hm
 simp only[Vu 3 k,EB];rw[A (k+2) (by omega),Et,Up];simp only[Vx]
 congr 1;apply Uv;intro j B;have:=List.mem_range.mp B;dsimp only[Function.comp_apply];rw[EQ l _ (by simp)]
 congr 1;simp only[Uy,show k-j=(k+2-3-j)+1 by omega,Us]
lemma Fj(A:Bool) (m:ℕ) (hm:3<=m) (l:Fin 26): DL A m l=CJ ((List.range (m-3)).map λ j => C4 2 (Bx l.1) (Bw l.1) ((true,A):: List.replicate (j+1) (false,false)++[(true,true)]++List.replicate (m-3-j) (false,false))):=by
 have B:∀k,2<=k ->
   Do A k l=CJ ((List.range (k-2)).map λ j =>
     C4 2 (Bx l.1) (Bw l.1)
      ((true,A):: List.replicate (j+1) (false,false)++[(true,true)]++List.replicate (k-3-j) (false,false))):=by
  intro k E;induction k,E using Wv with
  | base=>simp[Do,CJ]
  | succ n hn ih =>
   have D:Do A (n+1) l=Vec26.add (CL 2 false false (Do A n l)) (CL 2 true true (CR A n l)):=by match n with | 0 | 1=>omega | _+2=>rfl
   rw[D,ih,Et,Fu A n (by omega) l,show n+1-2=(n-2)+1 by omega,
     Ww,XM,Xb,Ga,Up]
   congr 1
   · congr 1;apply Uv;intro j C;have:=List.mem_range.mp C;dsimp only[Function.comp_apply];rw[EQ l _ (by simp)]
     congr 1;simp only[Xa,Uy,show n+1-3-j=(n-3-j)+1 by omega,Us]
   · simp only[CJ,Fc];rw[EQ l _ (by simp)];congr 1;simp[show n-2+1=n-1 by omega]
 obtain⟨k,rfl⟩:=Vy hm
 simp only[Vu 3 k,DL];rw[B (k+2) (by omega),Et,Up];simp only[Vx]
 congr 1;apply Uv;intro j C;have:=List.mem_range.mp C;dsimp only[Function.comp_apply];rw[EQ l _ (by simp)]
 congr 1;simp only[Xa,Uy,show k-j=(k+2-3-j)+1 by omega,Us]
lemma Hc(m:ℕ) (hm:3<=m) (l:Fin 26): EA m l=CJ ((List.range (m-4)).flatMap λ A => (List.range (A+1)).map λ B => C4 2 (Bx l.1) (Bw l.1) (List.replicate (B+1) (false,false)++[(true,true)] ++ List.replicate (A+1-B) (false,false)++[(true,true)] ++ List.replicate (m-4-A) (false,false))):=by
 have D:∀k,2<=k ->
   Eh k l=CJ ((List.range (k-3)).flatMap λ A =>
     (List.range (A+1)).map λ B =>
       C4 2 (Bx l.1) (Bw l.1)
         (List.replicate (B+1) (false,false)++[(true,true)] ++
          List.replicate (A+1-B) (false,false)++[(true,true)] ++
          List.replicate (k-4-A) (false,false))):=by
  intro k H;induction k,H using Wv with
  | base=>simp[Eh,CJ]
  | succ n hn ih =>
   by_cases G:n=2
   · subst G;simp[Eh,CJ]
   · have E:Eh (n+1) l=Vec26.add (CL 2 false false (Eh n l)) (CL 2 true true (DU true n l)):=by
       match n with | 0 | 1 | 2=>omega | _+3=>rfl
     rw[E,ih,Et,Dy true n (by omega) l,Et,
       show n+1-3=(n-3)+1 by omega,Ww,List.flatMap_append,List.flatMap_singleton,Ga]
     congr 1
     · rw[XC];congr 1;apply XN;intro A C;have:=List.mem_range.mp C;rw[Up];apply Uv;intro B _;dsimp only[Function.comp_apply];rw[EQ l _ (by simp)]
       congr 1;simp only[Uy,show n+1-4-A=(n-4-A)+1 by omega,Us]
     · rw[Up];congr 1;rw[show n-2=(n-3)+1 by omega];apply Uv;intro B F
       have:=List.mem_range.mp F;dsimp only[Function.comp_apply];rw[EQ l _ (by simp)]
       congr 1;simp only[Uy,show n+1-4-(n-3)=0 by omega,List.replicate_zero,List.append_nil]
 obtain⟨k,rfl⟩:=Vy hm
 simp only[Vu 3 k,EA];rw[D (k+2) (by omega),Et,XC]
 congr 1;rw[show k+3-4=k+2-3 by omega];apply XN;intro A C
 have:=List.mem_range.mp C;rw[Up];apply Uv;intro B _
 dsimp only[Function.comp_apply];rw[EQ l _ (by simp)]
 congr 1;simp only[Uy,show k+2-3-A=(k+2-4-A)+1 by omega,Us]
lemma Md(n:ℕ) (E:3<=n) (I:n<=7) (l:Fin 26) (A:ℕ) (B:A<26) (a b c:ℕ) (C:a+b+c<=4):((EB n l).get A).get a b c<=4*20854:=by
 rw[HQ n E l]
 refine Wh (Gb _ 20854 (λ v G s F x y z D=>by
  rcases List.mem_map.mp G with⟨j,H,rfl⟩;have:=List.mem_range.mp H
  refine Eb _ ?_ ?_ l s F x y z D <;>
   (simp only[U5,U6,U7,U8];omega)) A B a b c C) ?_
 simp only[U1,U2];omega
lemma I2(E:Bool) (n:ℕ) (F:3<=n) (J:n<=7) (l:Fin 26) (A:ℕ) (B:A<26) (a b c:ℕ) (C:a+b+c<=4):((DL E n l).get A).get a b c<=4*20854:=by
 rw[Fj E n F l]
 refine Wh (Gb _ 20854 (λ v I s H x y z D=>by
  rcases List.mem_map.mp I with⟨j,G,rfl⟩;have:=List.mem_range.mp G
  refine Eb _ ?_ ?_ l s H x y z D <;>
   (simp only[U5,U6,U7,U8];omega)) A B a b c C) ?_
 simp only[U1,U2];omega
lemma NJ(n:ℕ) (J:3<=n) (N:n<=7) (l:Fin 26) (A:ℕ) (D:A<26) (a b c:ℕ) (E:a+b+c<=4):((EA n l).get A).get a b c<=6*20854:=by
 rw[Hc n J l]
 refine Wh (Gb _ 20854 (λ v M s L x y z F=>by
  rcases List.mem_flatMap.mp M with⟨B,H,G⟩;rcases List.mem_map.mp G with⟨C,I,rfl⟩
  have:=List.mem_range.mp H;have:=List.mem_range.mp I
  refine Eb _ ?_ ?_ l s L x y z F <;>
   (simp only[U5,U6,U7,U8];omega)) A D a b c E) ?_
 have K:((List.range (n-4)).flatMap λ B=>(List.range (B+1)).map λ C =>
   C4 2 (Bx l.1) (Bw l.1)
    (List.replicate (C+1) (false,false)++[(true,true)] ++
     List.replicate (B+1-C) (false,false)++[(true,true)] ++
     List.replicate (n-4-B) (false,false))).length<=6:=by
  rw[List.length_flatMap];simp only[U1,U2];rcases hn:n-4 with _ | _ | _ | _ | k<;>try omega
  all_goals decide
 nlinarith
lemma I3{d m0:ℕ} {f g:ℕ->ℤ} (A:∀n,m0<=n->f n=g n): ∀m,m0<=m->DP d f m=DP d g m:=by
 induction d with
 | zero=>exact A
 | succ d ih=>intro m hm;rw[Fq,Fq,ih (m+1) (by omega),ih m hm]
lemma EG{d m0 k:ℕ} (D:k<=4) (F:ℕ->Fin 26->Xj Tet) (B:∀n,m0<=n->∀l,F (n+1) l=CL 2 false false (F n l)) (A:∀l:Fin 26,∀sid<26,∀a b c,a+b+c<=k->DP d (λ n=>(((F n l).get sid).get a b c:ℤ)) m0=0): ∀m,m0<=m->∀l:Fin 26,∀sid<26,∀a b c,a+b+c<=k->DP d (λ n=>(((F n l).get sid).get a b c:ℤ)) m=0 :=
 Di D F (λ _ _=>Vec26.zero) (λ n C l=>by rw[Fc];exact B n C l)
  (λ n _ _ _ E _ _ _ _=>by simp only[Xf _ E,Xh,Vq];exact FN d n) A
lemma E3{d m0:ℕ} {f:ℕ->ℤ} (E:1<=m0) (D:∀m,m0-1<=m->DP d f m=0):∀m,m0<=m->DP d (λ n=>f (n-1)) m=0:=by
 have C:∀k A,1<=A->DP k (λ n=>f (n-1)) A=DP k f (A-1):=by
  intro k;induction k with
  | zero=>intro _ _;rfl
  | succ k ih=>intro A B;rw[Fq,Fq,ih (A+1) (by omega),ih A B,show A+1-1=A-1+1 by omega]
 intro m hm;rw[C d m (by omega)];exact D (m-1) (by omega)
lemma JT{d F m0 k:ℕ} (Y:F<=d) (K:1<=m0) (J:k<=4) (B:Bool) (G:ℕ->Fin 26->Xj Tet) (M:∀m,m0-1<=m->∀l:Fin 26,∀A<26,∀a b c,a+b+c<=k->DP F (λ n=>(((G n l).get A).get a b c:ℤ)) m=0): ∀m,m0<=m->∀l:Fin 26,∀A<26,∀a b c,a+b+c<=k -> DP d (λ n=>(((CL 2 false false (CL 2 true B (G (n-1) l))).get A).get a b c:ℤ)) m=0 :=
 λ m hm l A D a b c C =>
  E4 false false _ J (λ S L s1 E T V U R =>
   E4 true B _ J (λ O I s2 H P X Q W =>
    Dx Y (E3 K λ t N=>M t N l s2 H P X Q W) O I) S L s1 E T V U R) m hm A D a b c C
lemma GJ{d E m0 k:ℕ} (X:E<=d) (I:1<=m0) (Q:k<=4) (G:ℕ->Fin 26->Xj Tet) (K:∀m,m0-1<=m->∀l:Fin 26,∀A<26,∀a b c,a+b+c+1<=k->DP E (λ n=>(((G n l).get A).get a b c:ℤ)) m=0): ∀m,m0<=m->∀l:Fin 26,∀A<26,∀a b c,a+b+c<=k -> DP d (λ n=>(((CL 2 false false (CL 2 true true (G (n-1) l))).get A).get a b c:ℤ)) m=0 :=
 λ m hm l A C a b c B =>
  E4 false false _ Q (λ R J s1 D S U T P =>
   HO _ (λ M H s2 F N W O V =>
    Dx X (E3 I λ t L=>K t L l s2 F N W O V) M H) R J s1 D S U T P) m hm A C a b c B
lemma Pe{F:ℕ->Fin 26->Xj Tet} (m0 k:ℕ) (C:k<=4) (B:∀n,m0<=n->n<=m0+1->∀l:Fin 26,∀sid<26,∀a b c,a+b+c<=4->((F n l).get sid).get a b c<2^40) (A:EX k (BU (F m0)) (BU (F (m0+1)))=true): ∀l:Fin 26,∀sid<26,∀a b c,a+b+c=k->DP 1 (λ n=>(((F n l).get sid).get a b c:ℤ)) m0=0 :=
 Na C (λ n D l s E x y z h=>by simp only[U3,U4,VO]at D;exact B n (by omega) (by omega) l s E x y z (by omega)) A
lemma Pf{F:ℕ->Fin 26->Xj Tet} (m0 k:ℕ) (C:k<=4) (B:∀n,m0<=n->n<=m0+2->∀l:Fin 26,∀sid<26,∀a b c,a+b+c<=4->((F n l).get sid).get a b c<2^38) (A:Ek k (BU (F m0)) (BU (F (m0+1))) (BU (F (m0+2)))=true): ∀l:Fin 26,∀sid<26,∀a b c,a+b+c=k->DP 2 (λ n=>(((F n l).get sid).get a b c:ℤ)) m0=0 :=
 Nb C (λ n D l s E x y z h=>by simp only[U3,U4,VO]at D;exact B n (by omega) (by omega) l s E x y z (by omega)) A
lemma Te{F:ℕ->Fin 26->Xj Tet} (m0 k:ℕ) (C:k<=4) (B:∀n,m0<=n->n<=m0+3->∀l:Fin 26,∀sid<26,∀a b c,a+b+c<=4->((F n l).get sid).get a b c<2^37) (A:HN k (BU (F m0)) (BU (F (m0+1))) (BU (F (m0+2))) (BU (F (m0+3)))=true): ∀l:Fin 26,∀sid<26,∀a b c,a+b+c=k->DP 3 (λ n=>(((F n l).get sid).get a b c:ℤ)) m0=0 :=
 Nc C (λ n D l s E x y z h=>by simp only[U3,U4,VO]at D;exact B n (by omega) (by omega) l s E x y z (by omega)) A
lemma I4(n:ℕ) (A:1<=n) (l:Fin 26):B9 (n+1) l=CL 2 false false (B9 n l):=by match n with | 0=>omega | _+1=>rfl
lemma Jh(A:Bool) (n:ℕ) (B:1<=n) (l:Fin 26):CR A (n+1) l=CL 2 false false (CR A n l):=by match n with | 0=>omega | _+1=>rfl
lemma OG(n:ℕ) (A:2<=n) (l:Fin 26):EE (n+1) l=CL 2 false false (EE n l):=by match n with | 0 | 1=>omega | _+2=>rfl
lemma Me(A:Bool) (n:ℕ) (B:2<=n) (l:Fin 26):EP A n l=CL 2 true A (B9 (n-1) l):=by match n with | 0 | 1=>omega | _+2=>rfl
lemma Qr(B A:Bool) (n:ℕ) (C:2<=n) (l:Fin 26):Dw B A n l=CL 2 true A (CR B (n-1) l):=by match n with | 0 | 1=>omega | _+2=>rfl
lemma H5{F:ℕ->Fin 26->Xj Tet} (m0:ℕ) (A:∀n,m0<=n->n<=m0+1->∀l:Fin 26,∀s<26,∀x y z,x+y+z<=4->((F n l).get s).get x y z<2^40) (D:EX 0 (BU (F m0)) (BU (F (m0+1)))=true) (C:EX 1 (BU (F m0)) (BU (F (m0+1)))=true): ∀l:Fin 26,∀s<26,∀x y z,x+y+z<=1->DP 1 (λ n=>(((F n l).get s).get x y z:ℤ)) m0=0:=λ l s B x y z E=>by
 rcases h:x+y+z with _ | _ | k
 · exact Pe m0 0 (by omega) A D l s B x y z h
 · exact Pe m0 1 (by omega) A C l s B x y z h
 · omega
lemma OH{F:ℕ->Fin 26->Xj Tet} (m0:ℕ) (A:∀n,m0<=n->n<=m0+2->∀l:Fin 26,∀s<26,∀x y z,x+y+z<=4->((F n l).get s).get x y z<2^38) (D:Ek 0 (BU (F m0)) (BU (F (m0+1))) (BU (F (m0+2)))=true) (C:Ek 1 (BU (F m0)) (BU (F (m0+1))) (BU (F (m0+2)))=true): ∀l:Fin 26,∀s<26,∀x y z,x+y+z<=1->DP 2 (λ n=>(((F n l).get s).get x y z:ℤ)) m0=0:=λ l s B x y z E=>by
 rcases h:x+y+z with _ | _ | k
 · exact Pf m0 0 (by omega) A D l s B x y z h
 · exact Pf m0 1 (by omega) A C l s B x y z h
 · omega
lemma FD{F:ℕ->Fin 26->Xj Tet} (m0 k:ℕ) (D:k<=4) (B:∀l:Fin 26,∀s<26,∀x y z,x+y+z<=k-1->DP 2 (λ n=>(((F n l).get s).get x y z:ℤ)) m0=0) (A:∀n,m0<=n->n<=m0+2->∀l:Fin 26,∀s<26,∀x y z,x+y+z<=4->((F n l).get s).get x y z<2^38) (E:Ek k (BU (F m0)) (BU (F (m0+1))) (BU (F (m0+2)))=true): ∀l:Fin 26,∀s<26,∀x y z,x+y+z<=k->DP 2 (λ n=>(((F n l).get s).get x y z:ℤ)) m0=0:=λ l s C x y z G=>by
 by_cases h:x+y+z<=k-1
 · exact B l s C x y z h
 · exact Pf m0 k D A E l s C x y z (by omega)
lemma Hs{F:ℕ->Fin 26->Xj Tet} (m0 k:ℕ) (D:k<=4) (B:∀l:Fin 26,∀s<26,∀x y z,x+y+z<=k-1->DP 3 (λ n=>(((F n l).get s).get x y z:ℤ)) m0=0) (A:∀n,m0<=n->n<=m0+3->∀l:Fin 26,∀s<26,∀x y z,x+y+z<=4->((F n l).get s).get x y z<2^37) (E:HN k (BU (F m0)) (BU (F (m0+1))) (BU (F (m0+2))) (BU (F (m0+3)))=true): ∀l:Fin 26,∀s<26,∀x y z,x+y+z<=k->DP 3 (λ n=>(((F n l).get s).get x y z:ℤ)) m0=0:=λ l s C x y z G=>by
 by_cases h:x+y+z<=k-1
 · exact B l s C x y z h
 · exact Te m0 k D A E l s C x y z (by omega)
lemma Fv(m:ℕ) (hm:2<=m):G5 1 m 1 (B9):=by
 have A:=El;have B:=Cn
 exact EG (by omega) B9 (λ n E=>I4 n (by omega))
  (H5 2 (λ n _ _ C s D x y z h=>by have:=J2 n (by omega) (by omega) C s D x y z h;omega)
   (by rw[A.2.1,A.2.2.1];exact B.1) (by rw[A.2.1,A.2.2.1];exact B.2.1)) m hm
lemma GR(m:ℕ) (hm:3<=m):G5 2 m 2 (B9):=by
 have A:=El;have E:=Cn
 exact EG (by omega) B9 (λ n D=>I4 n (by omega))
  (FD 3 2 (by omega) (λ B s C x y z h=>Dx (by omega:1<=2) (λ n D=>Fv n (by omega) B s C x y z h) 3 (VM 3))
   (λ n _ _ B s C x y z h=>by have:=J2 n (by omega) (by omega) B s C x y z h;omega)
   (by rw[A.2.2.1,A.2.2.2.1,A.2.2.2.2.1];exact E.2.2.1)) m hm
lemma JM(m:ℕ) (hm:4<=m):G5 2 m 3 (B9):=by
 have A:=El;have D:=Cn
 exact EG (by omega) B9 (λ n E=>I4 n (by omega))
  (FD 4 3 (by omega) (λ B s C x y z h=>GR 4 (by omega) B s C x y z h)
   (λ n _ _ B s C x y z h=>by have:=J2 n (by omega) (by omega) B s C x y z h;omega)
   (by rw[A.2.2.2.1,A.2.2.2.2.1,A.2.2.2.2.2.1];exact D.2.2.2.1)) m hm
lemma Oc(m:ℕ) (hm:5<=m):G5 3 m 4 (B9):=by
 have A:=El;have E:=Cn
 exact EG (by omega) B9 (λ n D=>I4 n (by omega))
  (Hs 5 4 (by omega) (λ B s C x y z h=>Dx (by omega:2<=3) (λ n D=>JM n (by omega) B s C x y z h) 5 (VM 5))
   (λ n _ _ B s C x y z h=>by have:=J2 n (by omega) (by omega) B s C x y z h;omega)
   (by rw[A.2.2.2.2.1,A.2.2.2.2.2.1,A.2.2.2.2.2.2.1,A.2.2.2.2.2.2.2.1];exact E.2.2.2.2.1)) m hm
lemma Ib(m:ℕ) (hm:3<=m):G5 1 m 1 (CR false):=by
 have A:=Fi;have B:=Cn
 exact EG (by omega) (CR false) (λ n E=>Jh false n (by omega))
  (H5 3 (λ n _ _ C s D x y z h=>by have:=LE false n (by omega) (by omega) C s D x y z h;omega)
   (by rw[A.2.2.1,A.2.2.2.1];exact B.2.2.2.2.2.1) (by rw[A.2.2.1,A.2.2.2.1];exact B.2.2.2.2.2.2.1)) m hm
lemma KW(m:ℕ) (hm:3<=m):G5 2 m 2 (CR false):=by
 have A:=Fi;have E:=Cn
 exact EG (by omega) (CR false) (λ n D=>Jh false n (by omega))
  (FD 3 2 (by omega) (λ B s C x y z h=>Dx (by omega:1<=2) (λ n D=>Ib n (by omega) B s C x y z h) 3 (VM 3))
   (λ n _ _ B s C x y z h=>by have:=LE false n (by omega) (by omega) B s C x y z h;omega)
   (by rw[A.2.2.1,A.2.2.2.1,A.2.2.2.2.1];exact E.2.2.2.2.2.2.2.1)) m hm
lemma QQ(m:ℕ) (hm:4<=m):G5 2 m 3 (CR false):=by
 have A:=Fi;have D:=Cn
 exact EG (by omega) (CR false) (λ n E=>Jh false n (by omega))
  (FD 4 3 (by omega) (λ B s C x y z h=>KW 4 (by omega) B s C x y z h)
   (λ n _ _ B s C x y z h=>by have:=LE false n (by omega) (by omega) B s C x y z h;omega)
   (by rw[A.2.2.2.1,A.2.2.2.2.1,A.2.2.2.2.2.1];exact D.2.2.2.2.2.2.2.2.1)) m hm
lemma Ht(m:ℕ) (hm:3<=m):G5 1 m 2 (CR true):=by
 intro l N J a b c I;have A:=GY;have H:=Cn;refine EG (by omega) (CR true) (λ n Q=>Jh true n (by omega)) (λ M s K x y z P=>?_) m hm l N J a b c I
 have G:∀n,3<=n->n<=4->∀B C,C<26->∀E D F,E+D+F<=4->((CR true n B).get C).get E D F<2^40 :=
   λ n _ _ B C L E D F h=>by have:=LE true n (by omega) (by omega) B C L E D F h;omega
 by_cases O:x+y+z<=1
 · exact H5 3 G (by rw[A.2.2.1,A.2.2.2.1];exact H.2.2.2.2.2.2.2.2.2.1) (by rw[A.2.2.1,A.2.2.2.1];exact H.2.2.2.2.2.2.2.2.2.2.1) M s K x y z O
 · exact Pe 3 2 (by omega) G (by rw[A.2.2.1,A.2.2.2.1];exact H.2.2.2.2.2.2.2.2.2.2.2.1) M s K x y z (by omega)
lemma QR(m:ℕ) (hm:4<=m):G5 2 m 3 (CR true):=by
 have A:=GY;have E:=Cn
 exact EG (by omega) (CR true) (λ n D=>Jh true n (by omega))
  (FD 4 3 (by omega) (λ B s C x y z h=>Dx (by omega:1<=2) (λ n D=>Ht n (by omega) B s C x y z h) 4 (VM 4))
   (λ n _ _ B s C x y z h=>by have:=LE true n (by omega) (by omega) B s C x y z h;omega)
   (by rw[A.2.2.2.1,A.2.2.2.2.1,A.2.2.2.2.2.1];exact E.2.2.2.2.2.2.2.2.2.2.2.2.1)) m hm
lemma Mf(m:ℕ) (hm:3<=m):G5 1 m 1 (EP false):=by
 intro l A C a b c B;rw[I3 (m0:=3) (g:=λ n=>(((CL 2 true false (B9 (n-1) l)).get A).get a b c:ℤ)) (λ n D=>by rw[Me false n (by omega) l]) m hm]
 exact E4 true false _ (by omega) (λ n D s E x y z h=>E3 (by omega:1<=3) (λ t F=>Fv t (by omega) l s E x y z h) n D) m hm A C a b c B
lemma PH(m:ℕ) (hm:4<=m):G5 2 m 2 (EP false):=by
 intro l A C a b c B;rw[I3 (m0:=4) (g:=λ n=>(((CL 2 true false (B9 (n-1) l)).get A).get a b c:ℤ)) (λ n D=>by rw[Me false n (by omega) l]) m hm]
 exact E4 true false _ (by omega) (λ n D s E x y z h=>E3 (by omega:1<=4) (λ t F=>GR t (by omega) l s E x y z h) n D) m hm A C a b c B
lemma Rs(m:ℕ) (hm:3<=m):G5 1 m 2 (EP true):=by
 intro l A C a b c B;rw[I3 (m0:=3) (g:=λ n=>(((CL 2 true true (B9 (n-1) l)).get A).get a b c:ℤ)) (λ n D=>by rw[Me true n (by omega) l]) m hm]
 exact HO _ (λ n D s E x y z h=>E3 (by omega:1<=3) (λ t F=>Fv t (by omega) l s E x y z (by omega)) n D) m hm A C a b c B
lemma PI(m:ℕ) (hm:4<=m):G5 1 m 1 (EE):=by
 have A:=KV;have B:=Cn
 exact EG (by omega) EE (λ n E=>OG n (by omega))
  (H5 4 (λ n _ _ C s D x y z h=>by have:=QP n (by omega) (by omega) C s D x y z h;omega)
   (by rw[A.2.2.1,A.2.2.2.1];exact B.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (by rw[A.2.2.1,A.2.2.2.1];exact B.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) m hm
lemma Rt(m:ℕ) (hm:4<=m):G5 2 m 2 (EE):=by
 have A:=KV;have E:=Cn
 exact EG (by omega) EE (λ n D=>OG n (by omega))
  (FD 4 2 (by omega) (λ B s C x y z h=>Dx (by omega:1<=2) (λ n D=>PI n (by omega) B s C x y z h) 4 (VM 4))
   (λ n _ _ B s C x y z h=>by have:=QP n (by omega) (by omega) B s C x y z h;omega)
   (by rw[A.2.2.1,A.2.2.2.1,A.2.2.2.2.1];exact E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) m hm
lemma PJ(G F:Bool) (m:ℕ) (hm:4<=m) (l:Fin 26) (A:ℕ) (B:A<26) (a b c:ℕ) (E:a+b+c<=2): DP (if G||F then 1 else if a+b+c<=1 then 1 else 2) (λ n=>(((Dw G F n l).get A).get a b c:ℤ)) m=0:=by
 rw[I3 (m0:=4) (g:=λ n=>(((CL 2 true F (CR G (n-1) l)).get A).get a b c:ℤ)) (λ n C=>by rw[Qr G F n (by omega) l]) m hm]
 cases G<;>cases F
 · simp only[Vi,Va,↓reduceIte];split_ifs with h1
   · exact E4 true false _ (by omega) (λ n C s D x y z h=>E3 (by omega:1<=4) (λ t H=>Ib t (by omega) l s D x y z h) n C) m hm A B a b c h1
   · exact E4 true false _ (by omega) (λ n C s D x y z h=>E3 (by omega:1<=4) (λ t H=>KW t (by omega) l s D x y z h) n C) m hm A B a b c E
 · simp only[Vi,↓reduceIte];exact HO _ (λ n C s D x y z h=>E3 (by omega:1<=4) (λ t H=>Ib t (by omega) l s D x y z (by omega)) n C) m hm A B a b c E
 · simp only[Vh,↓reduceIte];exact E4 true false _ (by omega) (λ n C s D x y z h=>E3 (by omega:1<=4) (λ t H=>Ht t (by omega) l s D x y z h) n C) m hm A B a b c E
 · simp only[Vh,↓reduceIte];exact HO _ (λ n C s D x y z h=>E3 (by omega:1<=4) (λ t H=>Ht t (by omega) l s D x y z (by omega)) n C) m hm A B a b c E
lemma Fk(n:ℕ) (K:2<=n) (l:Fin 26) (A:ℕ) (B:A<26) (a b c:ℕ) (R:a+b+c=0): ((DU true n l).get A).get a b c=0:=by
 rw[Dy true n K l]
 have C:∀L:List (Xj Tet),(∀v∈L,(v.get A).get a b c=0)->((CJ L).get A).get a b c=0:=by
  intro L;induction L with
  | nil=>intro _;simp[CJ,Xf _ B,Xh]
  | cons v vs ih=>intro h;simp[CJ,Xd _ _ B,Xg,h v Uu,ih (λ w M=>h w (Ut _ M))]
 refine C _ λ v N=>?_;rcases List.mem_map.mp N with⟨j,O,rfl⟩;have Q:j < n-2:=List.mem_range.mp O;have G:=E0 l.1 l.isLt
 have H:1<=(List.replicate (j+1) (false,false)++[(true,true)]++List.replicate (n-2-j) (false,false)).length:=by simp only[U5,U6,U7,U8];omega
 rw[GA 2 ⟨_,G.2.1⟩ ⟨_,G.2.2.1⟩ _ H A B a b c (by omega),Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
 intro S J;simp only[V4,V5,VD]at J
 have hjlt:j+1<(List.replicate (j+1) (false,false)++[(true,true)]++List.replicate (n-2-j) (false,false)).length:=by simp only[U5,U6,U7,U8];omega
 let D:=List.replicate (j+1) (false,false)++[(true,true)]++List.replicate (n-2-j) (false,false)
 have E:D[j+1]'hjlt=(true,true):=by dsimp only[D];rw[List.getElem_append_left (by simp),List.getElem_append_right (by simp)];simp
 have P:S 2 ⟨j+1,hjlt⟩=true:=by
  have I:=J.1.2.1 ⟨j+1,hjlt⟩ (by change (D[j+1]'hjlt).2=true;rw[E])
  change S 2 ⟨j+1,hjlt⟩=(D[j+1]'hjlt).1 at I;rw[E]at I;exact I
 have F:(S 2 ⟨j+1,hjlt⟩).toNat<=Db S 2 :=
  show (S 2 ⟨j+1,hjlt⟩).toNat <= ∑c,(S 2 c).toNat from
   Finset.single_le_sum (f:=λ c=>(S 2 c).toNat) (λ _ _=>Wi _) (V5 (⟨j+1,hjlt⟩:Fin _))
 rw[P,J.2.2.2]at F;simp at F;omega
lemma NK(m:ℕ) (hm:4<=m):G5 2 m 1 (DU false):=by
 have A:=JL;have B:=Cn
 exact Di (by omega) (DU false) _ (λ n F=>Is false n (by omega))
  (JT (by omega:1<=2) (by omega) (by omega) false B9 (λ t E=>Fv t (by omega)))
  (OH 4 (λ n _ _ C s D x y z h=>by have:=Jg false n (by omega) (by omega) C s D x y z h;omega)
   (by rw[A.2.1,A.2.2.1,A.2.2.2.1];exact B.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
   (by rw[A.2.1,A.2.2.1,A.2.2.2.1];exact B.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) m hm
lemma Qs(m:ℕ) (hm:4<=m):G5 3 m 2 (DU false):=by
 have A:=JL;have E:=Cn
 exact Di (by omega) (DU false) _ (λ n D=>Is false n (by omega))
  (JT (by omega:2<=3) (by omega) (by omega) false B9 (λ t F=>GR t (by omega)))
  (Hs 4 2 (by omega) (λ B s C x y z h=>Dx (by omega:2<=3) (λ n D=>NK n (by omega) B s C x y z h) 4 (VM 4))
   (λ n _ _ B s C x y z h=>by have:=Jg false n (by omega) (by omega) B s C x y z h;omega)
   (by rw[A.2.1,A.2.2.1,A.2.2.2.1,A.2.2.2.2];exact E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) m hm
lemma LF(m:ℕ) (hm:4<=m) (l:Fin 26) (A:ℕ) (C:A<26) (a b c:ℕ) (B:a+b+c=0): DP 1 (λ n=>(((DU true n l).get A).get a b c:ℤ)) m=0:=by simp only[DP,Δ,Fk (m+1) (by omega) l A C a b c B,Fk m (by omega) l A C a b c B];ring
lemma LG(m:ℕ) (hm:3<=m):G5 2 m 1 (DU true):=by
 have C:=GQ;have D:=Cn
 exact Di (by omega) (DU true) _ (λ n F=>Is true n (by omega))
  (GJ (by omega:1<=2) (by omega) (by omega) B9 (λ t E A s B x y z h=>Fv t (by omega) A s B x y z (by omega)))
  (FD 3 1 (by omega)
   (λ A s B x y z h=>by simp only[DP,Δ,Fk 3 (by omega) A s B x y z (by omega),Fk 4 (by omega) A s B x y z (by omega),Fk 5 (by omega) A s B x y z (by omega)];ring)
   (λ n _ _ A s B x y z h=>by have:=Jg true n (by omega) (by omega) A s B x y z h;omega)
   (by rw[C.1,C.2.1,C.2.2.1];exact D.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) m hm
lemma JN(m:ℕ) (hm:4<=m):G5 2 m 2 (DU true):=by
 have C:=GQ;have D:=Cn
 exact Di (by omega) (DU true) _ (λ n F=>Is true n (by omega))
  (GJ (by omega:1<=2) (by omega) (by omega) B9 (λ t E A s B x y z h=>Fv t (by omega) A s B x y z (by omega)))
  (FD 4 2 (by omega) (λ A s B x y z h=>LG 4 (by omega) A s B x y z h)
   (λ n _ _ A s B x y z h=>by have:=Jg true n (by omega) (by omega) A s B x y z h;omega)
   (by rw[C.2.1,C.2.2.1,C.2.2.2.1];exact D.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) m hm
lemma Od(m:ℕ) (hm:4<=m):G5 3 m 3 (DU true):=by
 have C:=GQ;have E:=Cn
 exact Di (by omega) (DU true) _ (λ n D=>Is true n (by omega))
  (GJ (by omega:2<=3) (by omega) (by omega) B9 (λ t F A s B x y z h=>GR t (by omega) A s B x y z (by omega)))
  (Hs 4 3 (by omega) (λ A s B x y z h=>Dx (by omega:2<=3) (λ n D=>JN n (by omega) A s B x y z h) 4 (VM 4))
   (λ n _ _ A s B x y z h=>by have:=Jg true n (by omega) (by omega) A s B x y z h;omega)
   (by rw[C.2.1,C.2.2.1,C.2.2.2.1,C.2.2.2.2];exact E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) m hm
lemma PX(m:ℕ) (hm:3<=m):G5 2 m 2 (EP false):=by
 intro l C A a b c E;by_cases J:4<=m
 · exact PH m J l C A a b c E
 · have G:m=3:=by omega
   subst G;by_cases O:a+b+c<=1
   · exact Dx (by omega:1<=2) (λ n P=>Mf n (by omega) l C A a b c O) 3 (VM 3)
   · have D:=El;have N:=Cn
     exact Pf 3 2 (by omega) (λ n _ _ B I H L K M h=>by
      rw[JS false n (by omega) B]
      have:((C4 2 (Bx B.1) (Bw B.1) (List.replicate (n-1) (false,false)++[(true,false)])).get I).get L K M<=20854:=by
       refine Eb _ ?_ ?_ B I H L K M h <;>
        (simp only[U5,U6,U7,U8];omega)
      omega)
      (by rw[G7 (F:=EP false 3) rfl D.2.1 rfl,G7 (F:=EP false 4) rfl D.2.2.1 rfl,G7 (F:=EP false 5) rfl D.2.2.2.1 rfl];exact N.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) l C A a b c (by omega)
lemma Mg(m:ℕ) (hm:4<=m):G5 2 m 1 (EB):=by
 have A:=I0;have B:=Cn
 exact Di (by omega) EB _ (λ n F=>Lj n (by omega))
  (JT (by omega:1<=2) (by omega) (by omega) false (EP false) (λ t E=>Mf t (by omega)))
  (OH 4 (λ n _ _ C s D x y z h=>by have:=Md n (by omega) (by omega) C s D x y z h;omega)
   (by rw[A.2.1,A.2.2.1,A.2.2.2.1];exact B.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
   (by rw[A.2.1,A.2.2.1,A.2.2.2.1];exact B.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) m hm
lemma QS(m:ℕ) (hm:4<=m):G5 3 m 2 (EB):=by
 have A:=I0;have E:=Cn
 exact Di (by omega) EB _ (λ n D=>Lj n (by omega))
  (JT (by omega:2<=3) (by omega) (by omega) false (EP false) (λ t F=>PX t (by omega)))
  (Hs 4 2 (by omega) (λ B s C x y z h=>Dx (by omega:2<=3) (λ n D=>Mg n (by omega) B s C x y z h) 4 (VM 4))
   (λ n _ _ B s C x y z h=>by have:=Md n (by omega) (by omega) B s C x y z h;omega)
   (by rw[A.2.1,A.2.2.1,A.2.2.2.1,A.2.2.2.2];exact E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) m hm
lemma KX(m:ℕ) (hm:4<=m) (l:Fin 26) (A:ℕ) (B:A<26) (a b c:ℕ) (I:a+b+c=0): DP 1 (λ n=>(((DL false n l).get A).get a b c:ℤ)) m=0:=by
 have C:=Go.1;have F:=Cn
 exact Di (k:=0) (by omega) (DL false) _ (λ n O=>IK false n (by omega))
  (GJ (VM 1) (by omega) (by omega) (CR false) (λ _ _ _ _ _ _ _ _ h=>by omega))
  (λ K s G x y z L=>Pe 4 0 (by omega)
   (λ n _ _ E H D M J N h=>by have:=I2 false n (by omega) (by omega) E H D M J N h;omega)
   (by rw[C.2.1,C.2.2.1];exact F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) K s G x y z (by omega)) m hm l A B a b c (by omega)
lemma PY(m:ℕ) (hm:4<=m):G5 2 m 2 (DL false):=by
 intro l N K a b c I;have A:=Go.1;have L:=Cn
 have G:∀n,4<=n->n<=6->∀B C,C<26->∀E D F,E+D+F<=4->((DL false n B).get C).get E D F<2^38 :=
  λ n _ _ B C M E D F h=>by have:=I2 false n (by omega) (by omega) B C M E D F h;omega
 exact Di (by omega) (DL false) _ (λ n O=>IK false n (by omega))
  (GJ (by omega:1<=2) (by omega) (by omega) (CR false) (λ t P J s H x y z h=>Ib t (by omega) J s H x y z (by omega)))
  (FD 4 2 (by omega)
   (FD 4 1 (by omega) (λ J s H x y z h=>Dx (by omega:1<=2) (λ n O=>KX n (by omega) J s H x y z (by omega)) 4 (VM 4))
    G (by rw[A.2.1,A.2.2.1,A.2.2.2.1];exact L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
   G (by rw[A.2.1,A.2.2.1,A.2.2.2.1];exact L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) m hm l N K a b c I
lemma Ll(m:ℕ) (hm:4<=m):G5 1 m 1 (DL true):=by
 have A:=Go.2;have D:=Cn
 exact Di (by omega) (DL true) _ (λ n F=>IK true n (by omega))
  (GJ (VM 1) (by omega) (by omega) (CR true) (λ t E B s C x y z h=>Ht t (by omega) B s C x y z (by omega)))
  (H5 4 (λ n _ _ B s C x y z h=>by have:=I2 true n (by omega) (by omega) B s C x y z h;omega)
   (by rw[A.2.1,A.2.2.1];exact D.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
   (by rw[A.2.1,A.2.2.1];exact D.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) m hm
lemma PZ(m:ℕ) (hm:4<=m):G5 2 m 2 (DL true):=by
 have C:=Go.2;have E:=Cn
 exact Di (by omega) (DL true) _ (λ n D=>IK true n (by omega))
  (GJ (by omega:1<=2) (by omega) (by omega) (CR true) (λ t F A s B x y z h=>Ht t (by omega) A s B x y z (by omega)))
  (FD 4 2 (by omega) (λ A s B x y z h=>Dx (by omega:1<=2) (λ n D=>Ll n (by omega) A s B x y z h) 4 (VM 4))
   (λ n _ _ A s B x y z h=>by have:=I2 true n (by omega) (by omega) A s B x y z h;omega)
   (by rw[C.2.1,C.2.2.1,C.2.2.2.1];exact E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) m hm
lemma Mh(m:ℕ) (hm:4<=m):G5 1 m 1 (EA):=by
 have A:=I1;have D:=Cn
 exact Di (by omega) EA _ (λ n F=>MG n (by omega))
  (GJ (VM 1) (by omega) (by omega) (DU true) (λ t E B s C x y z h=>by
   simp only[DP,Δ,Fk (t+1) (by omega) B s C x y z (by omega),Fk t (by omega) B s C x y z (by omega)];ring))
  (H5 4 (λ n _ _ B s C x y z h=>by have:=NJ n (by omega) (by omega) B s C x y z h;omega)
   (by rw[A.2.1,A.2.2.1];exact D.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
   (by rw[A.2.1,A.2.2.1];exact D.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) m hm
lemma QT(m:ℕ) (hm:4<=m):G5 3 m 2 (EA):=by
 have C:=I1;have E:=Cn
 exact Di (by omega) EA _ (λ n D=>MG n (by omega))
  (GJ (by omega:2<=3) (by omega) (by omega) (DU true) (λ t F A s B x y z h=>LG t (by omega) A s B x y z (by omega)))
  (Hs 4 2 (by omega) (λ A s B x y z h=>Dx (by omega:1<=3) (λ n D=>Mh n (by omega) A s B x y z h) 4 (VM 4))
   (λ n _ _ A s B x y z h=>by have:=NJ n (by omega) (by omega) A s B x y z h;omega)
   (by rw[C.2.1,C.2.2.1,C.2.2.2.1,C.2.2.2.2];exact E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) m hm
end OMA.A146123Proof
open Finset
namespace OMA.A146123Proof
section
open Finset
lemma SX{α:Type*} [Fintype α] {p:α->Prop} [DecidablePred p] {x:α}:x∈univ.filter p↔p x:=by simp
abbrev VT:=Fin 26->Xj Tet
abbrev V0:VT:=λ _=>Vec26.zero
abbrev sL(L:List VT):VT:=λ l=>CJ (L.map (· l))
abbrev Q5:=List (List (Bool×Bool))
abbrev JO(l:Fin 26) s:=C4 2 (Bx l.1) (Bw l.1) s
abbrev ES(L:Q5):VT:=λ l=>CJ (L.map (JO l))
abbrev eQ(A B C D:VT) s (q:DG):=DB A B C D s q.1.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1
abbrev eP n q:=eQ (B9 n) (B9 n) (B9 n) (B9 n) 0 q
abbrev Fw(F:VT):Prop:=∀l r:Fin 26,∀a b c,a+b+c<=4->(B3 (F l) (Bx r.1) (Bw r.1)).get a b c<2^18
lemma Jv(F:VT) (a b c d:ℕ) (x y z:ℤ) (s:ℕ):D5 V0 F a b c d x y z s=0:=by simp only[D5,V0];split_ifs;simp[Hx,Xh];all_goals rfl
lemma Mi(F:VT) (a b c d:ℕ) (x y z:ℤ) (s:ℕ):D5 F V0 a b c d x y z s=0:=by simp only[D5,V0];split_ifs;simp[Hx,Xh];all_goals rfl
lemma Mj(a b c d:Bool):FB (λ _ _ _ _=>0) a b c d=0:=by simp[FB]
lemma JD(B C D:VT) (s a b c d:ℕ):DB V0 B C D s a b c d=0:=by simp only[DB,Jv,Mj,VY,VX,VL,WL]
lemma Lq(A C D:VT) (s a b c d:ℕ):DB A V0 C D s a b c d=0:=by simp only[DB,Mi,Mj,VY,VX,VL,WL]
lemma Lr(A B D:VT) (s a b c d:ℕ):DB A B V0 D s a b c d=0:=by simp only[DB,Jv,Mj,VY,VL,WL]
lemma Lm(v:Xj Tet) (R A a b c:ℕ): (B3 v R A).get a b c = ∑s:Fin 26,if (((Bw s.1|||A)&&&(Bx s.1 ^^^ R))==0)=true then (v.get s.1).get a b c else 0 :=
 FX (λ s=>((Bw s|||A)&&&(Bx s ^^^ R))==0) v.get a b c
lemma Gw(L:List VT) (B C D:VT) (s a b c d:ℕ):DB (sL L) B C D s a b c d=(L.map λ F=>DB F B C D s a b c d).sum:=by induction L with | nil=>exact JD B C D s a b c d | cons F Fs ih=>simp only[Uq,Uw,<-ih];exact L8 F (sL Fs) B C D s a b c d
lemma Kv(A:VT) (L:List VT) (C D:VT) (s a b c d:ℕ):DB A (sL L) C D s a b c d=(L.map λ F=>DB A F C D s a b c d).sum:=by induction L with | nil=>exact Lq A C D s a b c d | cons F Fs ih=>simp only[Uq,Uw,<-ih];exact L9 A F (sL Fs) C D s a b c d
lemma Kw(A B:VT) (L:List VT) (D:VT) (s a b c d:ℕ):DB A B (sL L) D s a b c d=(L.map λ F=>DB A B F D s a b c d).sum:=by induction L with | nil=>exact Lr A B D s a b c d | cons F Fs ih=>simp only[Uq,Uw,<-ih];exact MA A B F (sL Fs) D s a b c d
def FE(x:ℕ):Xj ℕ :=
 let X:=Nat.pow 2 21320;let N:=Nat.pow 2 9840;let B:=Nat.pow 2 4920;let M:=Nat.pow 2 3280;let A:=Nat.pow 2 1640;let F:=Nat.mod x X;let G:=Nat.div x X;let O:=Nat.mod F N;let E:=Nat.div F N;let R:=Nat.mod O B;let c:=Nat.div O B;let t:=Nat.mod R A;let W:=Nat.div R A;let u:=Nat.mod W A;let v2:=Nat.div W A;let v3:=Nat.mod c A;let a:=Nat.div c A;let v:=Nat.mod a A;let w:=Nat.div a A;let Z:=Nat.mod E B;let I:=Nat.div E B;let v6:=Nat.mod Z A;let V:=Nat.div Z A;let z:=Nat.mod V A;let v8:=Nat.div V A;let H:=Nat.mod I M;let D:=Nat.div I M;let y:=Nat.mod H A;let i:=Nat.div H A;let q:=Nat.mod D A;let j:=Nat.div D A;let Q:=Nat.mod G N;let K:=Nat.div G N;let P:=Nat.mod Q B;let U:=Nat.div Q B;let n:=Nat.mod P A;let b:=Nat.div P A;let m:=Nat.mod b A;let o:=Nat.div b A;let p:=Nat.mod U A;let Y:=Nat.div U A;let g:=Nat.mod Y A;let s:=Nat.div Y A;let S:=Nat.mod K B;let L:=Nat.div K B;let f:=Nat.mod S A;let T:=Nat.div S A;let k:=Nat.mod T A;let h:=Nat.div T A;let J:=Nat.mod L M;let C:=Nat.div L M;let l:=Nat.mod J A;let e:=Nat.div J A;let r:=Nat.mod C A;let d:=Nat.div C A
 ⟨t,u,v2,v3,v,w,v6,z,v8,y,i,q,j,
  n,m,o,p,g,s,f,k,h,l,e,r,d⟩
structure Tet5U where
 (d0 d1 d2 d3 d4:Xj ℕ)
def Mk(v:Xj Xk):Xj Tet5U :=
 Vec26.ofFn λ r=>let t:=v.get r;⟨FE t.s0,FE t.s1,FE t.s2,FE t.s3,FE t.s4⟩
def E5(A:Xj Tet5U) (l r d:ℕ):ℕ :=
 let t:=A.get r
 (match d with | 0=>t.d0 | 1=>t.d1 | 2=>t.d2 | 3=>t.d3 | _=>t.d4).get l
def Dp(v:Xj Xk):Xj Tet5U:=Mk (Gu v)
structure S4 where
 (s00 s10 s01 s11:ℕ)
def Ru(a b c:ℕ):ℕ->S4 | 0=>⟨a,b,c,0⟩ | n+1=>⟨a,b,c,n.succ⟩
def Rv(a b:ℕ):ℕ->ℕ->S4 | 0,d=>Ru a b 0 d | n+1,d=>Ru a b n.succ d
def Rw(a:ℕ):ℕ->ℕ->ℕ->S4 | 0,c,d=>Rv a 0 c d | n+1,c,d=>Rv a n.succ c d
def QU:ℕ->ℕ->ℕ->ℕ->S4 | 0,b,c,d=>Rw 0 b c d | n+1,b,c,d=>Rw n.succ b c d
def Rx(p:ℕ):ℕ->ℕ×ℕ | 0=>(p,0) | n+1=>(p,n.succ)
def Nf:ℕ->ℕ->ℕ×ℕ | 0,n=>Rx 0 n | p+1,n=>Rx p.succ n
def QV(A B:ℕ):ℕ->ℕ->S4
 | 0,raw11=>QU A (Nat.sub A B) A (Nat.sub (Nat.add A raw11) B)
 | r01+1,raw11=>QU A (Nat.sub A B) (Nat.sub A r01.succ) (Nat.sub (Nat.add A raw11) (Nat.add B r01.succ))
def QW(A:ℕ):ℕ->ℕ->ℕ->S4
 | 0,raw01,raw11=>QV A 0 raw01 raw11
 | r10+1,raw01,raw11=>QV A r10.succ raw01 raw11
def Ji(B:Xj Tet5U) (d:ℕ) (H E:Bool) (G C F D A:ℕ):S4 :=
 if H then
  if E then QW A (E5 B C F d) (E5 B G D d) (E5 B C D d)
  else QU A (Nat.sub A (E5 B C F d)) 0 0
 else if E then QU A 0 (Nat.sub A (E5 B G D d)) 0
 else ⟨A,0,0,0⟩
def FQ(E F D B A C:ℕ):ℕ :=
 match E with
 | 0=>0
 | ph1+1 =>
  match F with
  | 0=>0
  | qh1+1 =>
   match D with
   | 0=>0
   | pv1+1 =>
    match B with
    | 0=>0
    | qv1+1 =>
     match Nat.mod (Nat.div (Nat.mul ph1.succ qh1.succ) A) 1099511627776 with
     | 0=>0
     | h1+1 =>
      match Nat.mod (Nat.div (Nat.mul pv1.succ qv1.succ) C) 1099511627776 with
      | 0=>0
      | v1+1=>Nat.mul h1.succ v1.succ
def KY(E I H C:S4) (A B D neg:ℕ):ℕ×ℕ :=
 match E,I,H,C with
 | ⟨ph00,ph10,ph01,ph11⟩,⟨qh00,qh10,qh01,qh11⟩,⟨pv00,pv10,pv01,pv11⟩,⟨qv00,qv10,qv01,qv11⟩ =>
  let G :=
   Nat.add (FQ ph11 qh00 pv10 qv10 A B)
   (Nat.add (FQ ph10 qh10 pv11 qv00 A B)
   (Nat.add (FQ ph01 qh10 pv01 qv10 A B)
   (Nat.add (FQ ph10 qh01 pv10 qv01 A B)
   (Nat.add (FQ ph01 qh01 pv00 qv11 A B)
   (Nat.add (FQ ph00 qh11 pv01 qv01 A B)
    (FQ ph11 qh11 pv11 qv11 A B))))))
  let F :=
   Nat.add (FQ ph10 qh00 pv10 qv00 A B)
   (Nat.add (FQ ph01 qh00 pv00 qv10 A B)
   (Nat.add (FQ ph00 qh10 pv01 qv00 A B)
   (Nat.add (FQ ph11 qh10 pv11 qv10 A B)
   (Nat.add (FQ ph00 qh01 pv00 qv01 A B)
   (Nat.add (FQ ph11 qh01 pv10 qv11 A B)
   (Nat.add (FQ ph10 qh11 pv11 qv01 A B)
    (FQ ph01 qh11 pv01 qv11 A B)))))))
  Nf (Nat.add D G) (Nat.add neg F)
def Ln(H G F E:Xj Tet5U) (N L c2 J:Bool) (b g f e T Y P X Z V Q a I M O K:ℕ) (d W c U D A B C R S pos neg:ℕ):ℕ×ℕ :=
 match Nat.mod (Nat.div (Nat.mul D A) R) 1099511627776 with
 | 0=>(pos,neg)
 | h00'+1 =>
  match Nat.mod (Nat.div (Nat.mul B C) S) 1099511627776 with
  | 0=>(pos,neg)
  | v00'+1 =>
   if !(N||L||c2||J) then Nf (Nat.add pos (Nat.mul h00'.succ v00'.succ)) neg
   else
    KY
     (Ji H d N L b g f e D)
     (Ji G W c2 J T Y P X A)
     (Ji F c N c2 Z V Q a B)
     (Ji E U L J I M O K C)
     R S (Nat.add pos (Nat.mul h00'.succ v00'.succ)) neg
def IL(G F E D:Xj Tet5U) (r p c2 o:Bool) (i s n q P l L k e Y H:ℕ) (W j M m I f J d g h C:ℕ) (c Z pos neg:ℕ):ℕ×ℕ :=
 let a:=Nat.add;let u:=Nat.sub;let b:=Nat.ble;let V:=a c 9
 if b H V then let B:=u V H;if b B 4 then
  let U:=a B e;let X:=a B Y;if b 3 U then if b 3 X then
   let O:=u U 3;let R:=u X 3;if b O 8 then if b R 8 then
    let S:=a Z 9
    if b C S then let A:=u S C;if b A 4 then
     let Q:=a A g;let K:=a A h;if b 3 Q then if b 3 K then
      let N:=u Q 3;let T:=u K 3;if b N 8 then if b T 8 then
       match E5 G i n c with
       | 0=>(pos,neg)
       | ph00'+1 =>
        match E5 F P L B with
        | 0=>(pos,neg)
        | qh00'+1 =>
         match E5 E W M Z with
         | 0=>(pos,neg)
         | pv00'+1 =>
          match E5 D I J A with
          | 0=>(pos,neg)
          | qv00'+1 =>
           match Il (a O (Nat.mul 9 R)) with
           | 0=>(pos,neg)
           | wH'+1 =>
            match Il (a N (Nat.mul 9 T)) with
            | 0=>(pos,neg)
            | wV'+1 =>
             Ln G F E D r p c2 o
              i s n q P l L k W j M m I f J d
              c B Z A ph00'.succ qh00'.succ pv00'.succ qv00'.succ wH'.succ wV'.succ pos neg
      else (pos,neg) else (pos,neg) else (pos,neg) else (pos,neg) else (pos,neg) else (pos,neg)
   else (pos,neg) else (pos,neg) else (pos,neg) else (pos,neg) else (pos,neg) else (pos,neg)
def HU(C A D B:Xj Tet5U) (G E c2 F:Bool) (l0 l1 r0 r1 bl0 bl1 br0 br1 dr0p dr1p dsump:ℕ) (vl0 vl1 vr0 vr1 mrl0 mrl1 mrr0 mrr1 dc0p dc1p dcsump:ℕ) (rem:ℕ):ℕ->ℕ->ℕ->ℕ×ℕ
 | 0,pos,neg=>(pos,neg)
 | k+1,pos,neg =>
  match IL C A D B G E c2 F
   l0 l1 r0 r1 bl0 bl1 br0 br1 dr0p dr1p dsump
   vl0 vl1 vr0 vr1 mrl0 mrl1 mrr0 mrr1 dc0p dc1p dcsump
   k (Nat.sub rem k) pos neg with
  | (p1,n1) =>
   HU C A D B G E c2 F
    l0 l1 r0 r1 bl0 bl1 br0 br1 dr0p dr1p dsump
    vl0 vl1 vr0 vr1 mrl0 mrl1 mrr0 mrr1 dc0p dc1p dcsump rem k p1 n1
structure QuadArgs where
 (c0 c1 c2 c3:Bool)
 (l0 l1 r0 r1 bl0 bl1 br0 br1 dr0p dr1p dsump:ℕ)
 (vl0 vl1 vr0 vr1 mrl0 mrl1 mrr0 mrr1 dc0p dc1p dcsump rem:ℕ)
def E6(sMC:ℕ) (q:DG):QuadArgs :=
 let A:=q.1.1;let B:=q.2.1.1;let C:=q.2.2.1.1;let E:=q.2.2.2.1;let Z:=Dl 0 A;let U:=Dm 0 A;let h:=Cr Z U;let k:=Cr Z (Nat.add U 4);let Y:=Dl 1 B;let V:=Dm 1 B;let j:=Cr Y V;let i:=Cr Y (Nat.add V 4);let e:=Da (Dl 2 C);let b:=Dm 2 C;let T:=Cr e (Da b);let c:=Cr e (Da (Nat.add b 1));let d:=Da (Dl 3 E);let X:=Dm 3 E;let R:=Cr d (Da X);let a:=Cr d (Da (Nat.add X 1));let H:=Dv 0 A;let G:=D2 0 A;let f:=Cr H G;let W:=Cr H (Nat.add G 4);let F:=Dv 2 C;let M:=D2 2 C;let S:=Cr F M;let g:=Cr F (Nat.add M 4);let J:=Da (Dv 1 B);let K:=D2 1 B;let N:=Cr J (Da K);let P:=Cr J (Da (Nat.add K 1));let L:=Da (Dv 3 E);let I:=D2 3 E;let Q:=Cr L (Da I);let O:=Cr L (Da (Nat.add I 1));let D:=C6 A
 ⟨Es 0 A,Es 1 B,Es 2 C,Es 3 E,
  h,k,j,i,T,c,R,a,
  Nat.sub (Nat.add 3 (Cw C 0)) (Cw A 0),Nat.sub (Nat.add 3 (Cw C 1)) (Cw A 1),Nat.sub (Nat.add 9 (C6 C)) D,
  f,W,S,g,N,P,Q,O,
  Nat.sub (Nat.add 3 (CT B 0)) (CT A 0),Nat.sub (Nat.add 3 (CT B 1)) (CT A 1),Nat.sub (Nat.add 9 (C6 B)) D,
  Nat.sub (Nat.sub 4 D) sMC⟩
def Gg(D C A B:Xj Tet5U) (a:QuadArgs):ℕ×ℕ :=
 HU D C A B a.c0 a.c1 a.c2 a.c3
  a.l0 a.l1 a.r0 a.r1 a.bl0 a.bl1 a.br0 a.br1 a.dr0p a.dr1p a.dsump
  a.vl0 a.vl1 a.vr0 a.vr1 a.mrl0 a.mrl1 a.mrr0 a.mrr1 a.dc0p a.dc1p a.dcsump
  a.rem (Nat.add a.rem 1) 0 0
def E8(D C A B:Xj Tet5U):List QuadArgs->ℕ->ℕ->ℕ×ℕ
 | [],p,n=>(p,n)
 | a :: as,p,n =>
  match Gg D C A B a with
  | (p1,n1) =>
   match Nf (Nat.add p p1) (Nat.add n n1) with
   | (p2,n2)=>E8 D C A B as p2 n2
def GM(D C A B:Xj Tet5U):List (QuadArgs×ℕ)->ℕ->ℕ->ℕ×ℕ
 | [],p,n=>(p,n)
 | (a,w):: xs,p,n =>
  match Gg D C A B a with
  | (p1,n1) =>
   match Nf (Nat.add p (Nat.mul w p1)) (Nat.add n (Nat.mul w n1)) with
   | (p2,n2)=>GM D C A B xs p2 n2
def JE(p:ℕ×ℕ) (v:ℕ):Bool:=match p with | (a,b)=>Nat.beq a (Nat.add b v)
def FH(p:ℕ×ℕ):ℤ:=match p with | (a,b)=>(a:ℤ)-(b:ℤ)
def Mw(q:DG):ℕ×ℕ :=
 let D:=C6 q.1.1;let E:=C6 q.2.1.1;let C:=C6 q.2.2.1.1;let G:=Nat.sub 4 D
 let rec go:ℕ->ℕ->ℕ->ℕ×ℕ
  | 0,m1,m2=>(m1,m2)
  | s+1,m1,m2 =>
   let t:=Nat.sub G s;let B:=Nat.add s D;let A:=Nat.add t D
   if Nat.ble C B&&Nat.ble B (Nat.add C 4)&&Nat.ble E A&&Nat.ble A (Nat.add E 4) then
    let H:=Nat.sub B C;let F:=Nat.sub A E
    go s (Fn m1 (Fn 2 (Fn (Nat.add s 1) (Fn (Nat.add H 1) (Fn (Nat.add t 1) (Nat.add F 1))))))
     (Fn m2 (Nat.add (Nat.add (Nat.div s 2) (Nat.div H 2)) (Nat.add (Nat.div t 2) (Nat.div F 2))))
   else go s m1 m2
 go (Nat.add G 1) 2 0
lemma FR(x a b:ℕ) (h:a<=b):(x%2^b)%2^a=x%2^a :=
 Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 h)
lemma D6(x a b:ℕ) (h:a<=b):(x%2^b)/2^a=(x/2^a)%2^(b-a):=by
 conv_lhs=>rw[show b=a+(b-a) by omega,Nat.pow_add]
 exact Nat.mod_mul_right_div_self x (2^a) (2^(b-a))
lemma Df(x a b:ℕ):(x/2^a)/2^b=x/2^(a+b):=by rw[XE,<-Nat.pow_add]
lemma Gp(x:ℕ) (D:x<2^42640) (l:ℕ) (F:l<26): (FE x).get l=(x/2^(1640*l))%2^1640:=by
 unfold FE;have E (a b:ℕ):Nat.div a b=a/b:=rfl;have C (a b:ℕ):Nat.mod a b=a%b:=rfl;have B (a b:ℕ):Nat.pow a b=a^b:=rfl;dsimp only;simp only[E,C,B];interval_cases l<;>simp only[Vec26.get]
 · simp only[Nat.mul_zero,Nat.pow_zero,XD];rw[FR _ 4920 9840 (by omega),FR _ 4920 21320 (by omega),FR _ 1640 4920 (by omega)]
 · rw[FR _ 4920 9840 (by omega),FR _ 4920 21320 (by omega),D6 _ 1640 4920 (by omega),FR _ 1640 3280 (by omega)]
 · rw[FR _ 4920 9840 (by omega),FR _ 4920 21320 (by omega),Df,D6 _ 3280 4920 (by omega)]
 · rw[FR _ 9840 21320 (by omega),D6 _ 4920 9840 (by omega),FR _ 1640 4920 (by omega)]
 · rw[FR _ 9840 21320 (by omega),D6 _ 4920 9840 (by omega),D6 _ 1640 4920 (by omega),Df,FR _ 1640 3280 (by omega)]
 · rw[FR _ 9840 21320 (by omega),D6 _ 4920 9840 (by omega),Df,D6 _ 3280 4920 (by omega),Df]
 · rw[D6 _ 9840 21320 (by omega),FR _ 4920 11480 (by omega),FR _ 1640 4920 (by omega)]
 · rw[D6 _ 9840 21320 (by omega),FR _ 4920 11480 (by omega),D6 _ 1640 4920 (by omega),Df,FR _ 1640 3280 (by omega)]
 · rw[D6 _ 9840 21320 (by omega),FR _ 4920 11480 (by omega),Df,D6 _ 3280 4920 (by omega),Df]
 · rw[D6 _ 9840 21320 (by omega),D6 _ 4920 11480 (by omega),FR _ 3280 6560 (by omega),FR _ 1640 3280 (by omega),Df]
 · rw[D6 _ 9840 21320 (by omega),D6 _ 4920 11480 (by omega),FR _ 3280 6560 (by omega),D6 _ 1640 3280 (by omega),Df,Df]
 · rw[D6 _ 9840 21320 (by omega),D6 _ 4920 11480 (by omega),D6 _ 3280 6560 (by omega),FR _ 1640 3280 (by omega),Df,Df]
 · rw[D6 _ 9840 21320 (by omega),D6 _ 4920 11480 (by omega),D6 _ 3280 6560 (by omega),D6 _ 1640 3280 (by omega),Df,Df,Df]
 · rw[FR _ 4920 9840 (by omega),FR _ 1640 4920 (by omega)]
 · rw[FR _ 4920 9840 (by omega),D6 _ 1640 4920 (by omega),Df,FR _ 1640 3280 (by omega)]
 · rw[FR _ 4920 9840 (by omega),Df,D6 _ 3280 4920 (by omega),Df]
 · rw[D6 _ 4920 9840 (by omega),Df,FR _ 1640 4920 (by omega)]
 · rw[D6 _ 4920 9840 (by omega),D6 _ 1640 4920 (by omega),Df,Df,FR _ 1640 3280 (by omega)]
 · rw[D6 _ 4920 9840 (by omega),Df,D6 _ 3280 4920 (by omega),Df,Df]
 · rw[Df,FR _ 1640 4920 (by omega)]
 · rw[Df,D6 _ 1640 4920 (by omega),Df,FR _ 1640 3280 (by omega)]
 · rw[Df,Df,D6 _ 3280 4920 (by omega),Df]
 · rw[Df,Df,FR _ 1640 3280 (by omega)]
 · rw[Df,Df,D6 _ 1640 3280 (by omega),Df]
 · rw[Df,Df,Df]
 · rw[Df,Df,Df,Df]
   have A:x/2^41000<2^1640:=by rw[Nat.div_lt_iff_lt_mul (pow_pos Ws _),<-pow_add];exact D
   exact (XJ A).symm
lemma NL:(2:ℕ)^42640=(2^1640)^26:=by rw[<-pow_mul]
lemma SY(t:Xk):t.getDeg 0=t.s0:=rfl
lemma SZ(t:Xk):t.getDeg 1=t.s1:=rfl
lemma Sa(t:Xk):t.getDeg 2=t.s2:=rfl
lemma Sb(t:Xk):t.getDeg 3=t.s3:=rfl
lemma Sc(t:Xk):t.getDeg 4=t.s4:=rfl
lemma Jj(V:Xj Xk) (l r d:ℕ) (B:l<26) (D:r<26) (E:d<=4) (A:(V.get r).getDeg d<2^42640):E5 (Mk V) l r d=GV V l r d:=by
 unfold E5 Mk;rw[Xc _ D]
 have C:(match d with | 0=>FE (V.get r).s0 | 1=>FE (V.get r).s1 | 2=>FE (V.get r).s2 | 3=>FE (V.get r).s3 | _=>FE (V.get r).s4).get l=((V.get r).getDeg d/2^(1640*l))%2^1640:=by
   rcases (by omega:d=0\/d=1\/d=2\/d=3\/d=4) with rfl | rfl | rfl | rfl | rfl
   · rw[SY]at A ⊢;exact Gp _ A l B
   · rw[SZ]at A ⊢;exact Gp _ A l B
   · rw[Sa]at A ⊢;exact Gp _ A l B
   · rw[Sb]at A ⊢;exact Gp _ A l B
   · rw[Sc]at A ⊢;exact Gp _ A l B
 rw[C];unfold GV JI;rw[L4 l B];rcases (by omega:d=0\/d=1\/d=2\/d=3\/d=4) with rfl | rfl | rfl | rfl | rfl
 · rw[SY];rfl
 · rw[SZ];rfl
 · rw[Sa];rfl
 · rw[Sb];rfl
 · rw[Sc];rfl
lemma Gq(F:VT) (O:Fw F) (l r d:ℕ) (I:l<26) (C:r<26) (J:d<=4): E5 (Dp (BU F)) l r d=EC (B3 (F ⟨l,I⟩) (Bx r) (Bw r)) d:=by
 let G:VT:=λ l=>Vec26.ofFn λ r=>B3 (F l) (Bx r) (Bw r)
 have N:Gu (BU F)=BU G:=(L2 F).trans (Xe _ _ λ R D=>by
  rw[BU,Xc _ D,Xc _ D];congr 1;funext A;rw[Xc _ D])
 have E:∀A:Fin 26,∀a b c,a+b+c=d->((G A).get r).get a b c<2^40:=λ A a b c Q=>by
  dsimp only[G];rw[Xc _ C];exact lt_trans (O A ⟨r,C⟩ a b c (by omega)) (XK (by decide) (by decide))
 have M:((BU G).get r).getDeg d<2^42640:=by
  rw[BU,Xc _ C,NL]
  have H:(F8 λ A=>(G A).get r).getDeg d = ∑j:Fin 26,EC ((G j).get r) d*(2^1640)^j.1:=by
   have P:(F8 λ A=>(G A).get r).getDeg d = ∑j:Fin 26,EC ((G j).get r) d*2^(1640*j.1):=by rcases (by omega:d=0\/d=1\/d=2\/d=3\/d=4) with rfl | rfl | rfl | rfl | rfl<;>first | (rw[SY];rfl) | (rw[SZ];rfl) | (rw[Sa];rfl) | (rw[Sb];rfl) | (rw[Sc];rfl)
   rw[P];exact V3 rfl λ j _=>by rw[pow_mul]
  rw[H];have K:0<(2:ℕ)^1640:=pow_pos Ws _;have L:∀j:Fin 26,EC ((G j).get r) d<2^1640:=λ j=>H8 _ d J (E j);generalize (2:ℕ)^1640=B at K L ⊢;exact HK K _ L
 unfold Dp;rw[N,Jj _ l r d I C J M,Ij G l r d I C J E];dsimp only[G];rw[Xc _ C]
lemma Gr(F:VT) (O:Fw F) (l r d:ℕ) (I:l<26) (C:r<26) (J:d<=4): E5 (Dp (CQ F)) l r d=D9 (B3 (F ⟨l,I⟩) (Bx r) (Bw r)) d:=by
 let G:VT:=λ l=>Vec26.ofFn λ r=>B3 (F l) (Bx r) (Bw r)
 have N:Gu (CQ F)=CQ G:=(L3 F).trans (Xe _ _ λ R D=>by
  rw[CQ,Xc _ D,Xc _ D];congr 1;funext A;rw[Xc _ D])
 have E:∀A:Fin 26,∀a b c,a+b+c=d->((G A).get r).get a b c<2^40:=λ A a b c Q=>by
  dsimp only[G];rw[Xc _ C];exact lt_trans (O A ⟨r,C⟩ a b c (by omega)) (XK (by decide) (by decide))
 have M:((CQ G).get r).getDeg d<2^42640:=by
  rw[CQ,Xc _ C,NL]
  have H:(Hz λ A=>(G A).get r).getDeg d = ∑j:Fin 26,D9 ((G j).get r) d*(2^1640)^j.1:=by
   have P:(Hz λ A=>(G A).get r).getDeg d = ∑j:Fin 26,D9 ((G j).get r) d*2^(1640*j.1):=by rcases (by omega:d=0\/d=1\/d=2\/d=3\/d=4) with rfl | rfl | rfl | rfl | rfl<;>first | (rw[SY];rfl) | (rw[SZ];rfl) | (rw[Sa];rfl) | (rw[Sb];rfl) | (rw[Sc];rfl)
   rw[P];exact V3 rfl λ j _=>by rw[pow_mul]
  rw[H];have K:0<(2:ℕ)^1640:=pow_pos Ws _;have L:∀j:Fin 26,D9 ((G j).get r) d<2^1640:=λ j=>Jt _ d J (E j);generalize (2:ℕ)^1640=B at K L ⊢;exact HK K _ L
 unfold Dp;rw[N,Jj _ l r d I C J M,Ik G l r d I C J E];dsimp only[G];rw[Xc _ C]
def Hu(x y:Tet):Tet :=
 ⟨x.v000-y.v000,x.v001-y.v001,x.v002-y.v002,x.v003-y.v003,x.v004-y.v004,x.v010-y.v010,x.v011-y.v011,x.v012-y.v012,x.v013-y.v013,x.v020-y.v020,x.v021-y.v021,x.v022-y.v022,x.v030-y.v030,x.v031-y.v031,x.v040-y.v040,x.v100-y.v100,x.v101-y.v101,x.v102-y.v102,x.v103-y.v103,x.v110-y.v110,x.v111-y.v111,x.v112-y.v112,x.v120-y.v120,x.v121-y.v121,x.v130-y.v130,x.v200-y.v200,x.v201-y.v201,x.v202-y.v202,x.v210-y.v210,x.v211-y.v211,x.v220-y.v220,x.v300-y.v300,x.v301-y.v301,x.v310-y.v310,x.v400-y.v400⟩
lemma H6(x y:Tet) (a b c:ℕ):(Hu x y).get a b c=x.get a b c-y.get a b c:=by rcases a with _|_|_|_|_|a<;>rcases b with _|_|_|_|_|b<;>rcases c with _|_|_|_|_|c<;>rfl
lemma OI(k:ℕ):EC Tet.zero k=0:=by change (∑a:Fin 5,∑b:Fin 5,if a.1+b.1<=k then Tet.zero.get a.1 b.1 (k-a.1-b.1)*2^(40*(a.1+9*b.1)) else 0)=0;simp[Xh]
lemma OJ(k:ℕ):D9 Tet.zero k=0:=by change (∑a:Fin 5,∑b:Fin 5,if a.1+b.1<=k then Tet.zero.get a.1 b.1 (k-a.1-b.1)*2^(40*((a.1+b.1)+9*(k-b.1))) else 0)=0;simp[Xh]
lemma LH(x y:Tet) (k:ℕ):EC (x.add y) k=EC x k+EC y k:=by
 change (∑a:Fin 5,∑b:Fin 5,if a.1+b.1<=k then (x.add y).get a.1 b.1 (k-a.1-b.1)*2^(40*(a.1+9*b.1)) else 0) =
  (∑a:Fin 5,∑b:Fin 5,if a.1+b.1<=k then x.get a.1 b.1 (k-a.1-b.1)*2^(40*(a.1+9*b.1)) else 0) +
  (∑a:Fin 5,∑b:Fin 5,if a.1+b.1<=k then y.get a.1 b.1 (k-a.1-b.1)*2^(40*(a.1+9*b.1)) else 0)
 simp only[Xg,<-V6];exact V3 rfl λ a _=>V3 rfl λ b _=>by split_ifs<;>ring
lemma LI(x y:Tet) (k:ℕ):D9 (x.add y) k=D9 x k+D9 y k:=by
 change (∑a:Fin 5,∑b:Fin 5,if a.1+b.1<=k then (x.add y).get a.1 b.1 (k-a.1-b.1)*2^(40*((a.1+b.1)+9*(k-b.1))) else 0) =
  (∑a:Fin 5,∑b:Fin 5,if a.1+b.1<=k then x.get a.1 b.1 (k-a.1-b.1)*2^(40*((a.1+b.1)+9*(k-b.1))) else 0) +
  (∑a:Fin 5,∑b:Fin 5,if a.1+b.1<=k then y.get a.1 b.1 (k-a.1-b.1)*2^(40*((a.1+b.1)+9*(k-b.1))) else 0)
 simp only[Xg,<-V6];exact V3 rfl λ a _=>V3 rfl λ b _=>by split_ifs<;>ring
lemma Oe(x y:Tet) (k:ℕ) (h:∀a b c,a+b+c<=4->y.get a b c<=x.get a b c): EC (Hu x y) k=EC x k-EC y k:=by
 have A:(Hu x y).add y=x:=Xi λ a b c B=>by rw[Xg,H6];exact Wm (h a b c B)
 have:=LH (Hu x y) y k;rw[A]at this;omega
lemma Of(x y:Tet) (k:ℕ) (h:∀a b c,a+b+c<=4->y.get a b c<=x.get a b c): D9 (Hu x y) k=D9 x k-D9 y k:=by
 have A:(Hu x y).add y=x:=Xi λ a b c B=>by rw[Xg,H6];exact Wm (h a b c B)
 have:=LI (Hu x y) y k;rw[A]at this;omega
abbrev G8(A B C D:Tet) (E F:Bool):Prop :=
 ∀a b c,a+b+c<=4 ->
  (E=true->B.get a b c<=A.get a b c) /\
  (F=true->C.get a b c<=A.get a b c) /\
  (E=true->F=true->B.get a b c+C.get a b c<=A.get a b c+D.get a b c/\D.get a b c<=B.get a b c)
def Fd(A C B E:Tet) (D F w x:Bool):Tet :=
 match w,x with
 | false,false=>A
 | true,false=>if D then Hu A C else Tet.zero
 | false,true=>if F then Hu A B else Tet.zero
 | true,true=>if D&&F then Hu (A.add E) (C.add B) else Tet.zero
lemma Gs(A C B D:Tet) (F E:Bool) (h:G8 A C B D F E) (w x:Bool) (a b c:ℕ) (G:a+b+c<=4):(Fd A C B D F E w x).get a b c<=A.get a b c:=by
 have H:=h a b c G;cases w<;>cases x<;>dsimp only[Fd]
 · exact le_rfl
 · split_ifs with hc;rw[H6];omega;simp[Xh]
 · split_ifs with hc;rw[H6];omega;simp[Xh]
 · split_ifs with hc;simp only[Vb]at hc;rw[H6,Xg,Xg];have:=H.2.2 hc.1 hc.2;omega;simp[Xh]
lemma IM(A C B E:Tet) (G F:Bool) (h:G8 A C B E G F) (w x:Bool) (a b c:ℕ) (H:a+b+c<=4): ((Fd A C B E G F w x).get a b c:ℤ) = if (!w||G)&&(!x||F) then match w,x with
    | false,false=>(A.get a b c:ℤ)
    | true,false=>(A.get a b c:ℤ)-C.get a b c
    | false,true=>(A.get a b c:ℤ)-B.get a b c
    | true,true=>(A.get a b c:ℤ)-C.get a b c-B.get a b c+E.get a b c
   else 0:=by
 have D:=h a b c H;cases w<;>cases x<;>cases G<;>cases F<;>simp only[Fd,H6,Xh,Xg,Bool.not_false,Bool.not_true,Vf,Vg,Vh,Vi,Bool.and_true,XO,XH,Bool.false_and,Va,↓reduceIte,Vq]
 · rw[Wl (D.2.1 rfl)]
 · rw[Wl (D.2.1 rfl)]
 · rw[Wl (D.1 rfl)]
 · rw[Wl (D.1 rfl)]
 · rw[Wl (D.2.2 rfl rfl).1,Vt,Vt];ring
lemma Q6(a b c d:ℕ):QU a b c d=⟨a,b,c,d⟩:=by cases a<;>cases b<;>cases c<;>cases d<;>rfl
lemma Mx(p n:ℕ):Nf p n=(p,n):=by cases p<;>cases n<;>rfl
lemma Ry(A C B D:ℕ): QW A C B D=⟨A,A-C,A-B,(A+D)-(C+B)⟩:=by cases C<;>cases B<;>simp[QW,QV,Q6]
lemma OK(U:Xj Tet5U) (A:Tet->ℕ->ℕ) (d:ℕ) (H G:Bool) (P I O J:ℕ) (B D C E:Tet) (hm:G8 B D C E H G) (K:E5 U I O d=A D d) (L:E5 U P J d=A C d) (N:E5 U I J d=A E d) (R:A Tet.zero d=0) (Q:∀x y,A (x.add y) d=A x d+A y d) (F:∀x y,(∀a b c,a+b+c<=4->y.get a b c<=x.get a b c)->A (Hu x y) d=A x d-A y d):
   let M:=Fd B D C E H G
   Ji U d H G P I O J (A B d)=⟨A (M false false) d,A (M true false) d,A (M false true) d,A (M true true) d⟩:=by
 dsimp only;unfold Ji;rw[K,L,N];cases H<;>cases G<;>simp only[Va,↓reduceIte,Ry,Q6,Fd,Bool.and_true,XO,Bool.false_and,R,Vn]
 · rw[F B C λ a b c h=>(hm a b c h).2.1 rfl]
 · rw[F B D λ a b c h=>(hm a b c h).1 rfl]
 · rw[F B D λ a b c h=>(hm a b c h).1 rfl,F B C λ a b c h=>(hm a b c h).2.1 rfl,
    F (B.add E) (D.add C) (λ a b c h=>by rw[Xg,Xg];exact ((hm a b c h).2.2 rfl rfl).1),Q,Q]
lemma QX(F:VT) (L:Fw F) (d:ℕ) (K:d<=4) (I H:Bool) (G E A B:ℕ) (D:G<26) (C:E<26) (N:A<26) (J:B<26) (hm:G8 (B3 (F ⟨G,D⟩) (Bx A) (Bw A)) (B3 (F ⟨E,C⟩) (Bx A) (Bw A)) (B3 (F ⟨G,D⟩) (Bx B) (Bw B)) (B3 (F ⟨E,C⟩) (Bx B) (Bw B)) I H):
  let M:=Fd (B3 (F ⟨G,D⟩) (Bx A) (Bw A)) (B3 (F ⟨E,C⟩) (Bx A) (Bw A)) (B3 (F ⟨G,D⟩) (Bx B) (Bw B)) (B3 (F ⟨E,C⟩) (Bx B) (Bw B)) I H
  Ji (Dp (BU F)) d I H G E A B (EC (B3 (F ⟨G,D⟩) (Bx A) (Bw A)) d) =
   ⟨EC (M false false) d,EC (M true false) d,EC (M false true) d,EC (M true true) d⟩ :=
 OK _ EC d I H G E A B _ _ _ _ hm (Gq F L E A d C N K) (Gq F L G B d D J K) (Gq F L E B d C J K) (OI d) (λ x y=>LH x y d) (λ x y h=>Oe x y d h)
lemma QY(F:VT) (L:Fw F) (d:ℕ) (K:d<=4) (I H:Bool) (G E A B:ℕ) (D:G<26) (C:E<26) (N:A<26) (J:B<26) (hm:G8 (B3 (F ⟨G,D⟩) (Bx A) (Bw A)) (B3 (F ⟨E,C⟩) (Bx A) (Bw A)) (B3 (F ⟨G,D⟩) (Bx B) (Bw B)) (B3 (F ⟨E,C⟩) (Bx B) (Bw B)) I H):
  let M:=Fd (B3 (F ⟨G,D⟩) (Bx A) (Bw A)) (B3 (F ⟨E,C⟩) (Bx A) (Bw A)) (B3 (F ⟨G,D⟩) (Bx B) (Bw B)) (B3 (F ⟨E,C⟩) (Bx B) (Bw B)) I H
  Ji (Dp (CQ F)) d I H G E A B (D9 (B3 (F ⟨G,D⟩) (Bx A) (Bw A)) d) =
   ⟨D9 (M false false) d,D9 (M true false) d,D9 (M false true) d,D9 (M true true) d⟩ :=
 OK _ D9 d I H G E A B _ _ _ _ hm (Gr F L E A d C N K) (Gr F L G B d D J K) (Gr F L E B d C J K) (OJ d) (λ x y=>LI x y d) (λ x y h=>Of x y d h)
lemma Rz(B F E A C D:ℕ): FQ B F E A C D=(((B*F)/C)%1099511627776)*(((E*A)/D)%1099511627776):=by
 have H (a b:ℕ):Nat.div a b=a/b:=rfl;have G (a b:ℕ):Nat.mod a b=a%b:=rfl;have I (a b:ℕ):Nat.mul a b=a*b:=rfl;cases B with
 | zero=>simp[FQ]
 | succ ph1 =>
  cases F with
  | zero=>simp[FQ]
  | succ qh1 =>
   cases E with
   | zero=>simp[FQ]
   | succ pv1 =>
    cases A with
    | zero=>simp[FQ]
    | succ qv1 =>
     dsimp only[FQ];simp only[H,G,I];cases K:((ph1.succ*qh1.succ)/C)%1099511627776 with
     | zero=>simp
     | succ h1 =>
      cases J:((pv1.succ*qv1.succ)/D)%1099511627776 with
      | zero=>simp
      | succ v1=>rfl
abbrev D0(B A:Tet) (s:ℕ) (x y z:ℤ):ℕ :=
 ∑a:Fin 5,∑b:Fin 5,∑c:Fin 5,
  if a.1+b.1+c.1=s/\0<=(a.1:ℤ)-x/\0<=(b.1:ℤ)-y/\0<=(c.1:ℤ)-z /\
   ((a.1:ℤ)-x)+((b.1:ℤ)-y)+((c.1:ℤ)-z)<=4
  then B.get a.1 b.1 c.1*A.get ((c.1:ℤ)-z).toNat ((b.1:ℤ)-y).toNat ((a.1:ℤ)-x).toNat else 0
lemma OL{D B C A:Tet} {s:ℕ} {x y z:ℤ} (F:∀a b c,a+b+c<=4->D.get a b c<=B.get a b c) (E:∀a b c,a+b+c<=4->C.get a b c<=A.get a b c) (G:s<=4): D0 D C s x y z<=D0 B A s x y z :=
 sum_le_sum λ a _=>sum_le_sum λ b _=>sum_le_sum λ c _=>by
  split_ifs with h
  · exact Nat.mul_le_mul (F _ _ _ (by omega)) (E _ _ _ (by omega))
  · exact le_rfl
lemma Jk(B C:Tet) (s A H G:ℕ) (x y z:ℤ) (P:s<=4) (e : -3<=x/\x<=3) (Y : -3<=y/\y<=3) (d : -3<=z/\z<=3) (T:A=s+9-(x+y+z+9).toNat) (E:A<=4) (M:(x+y+z+9).toNat<=s+9) (S:H=A+(x+3).toNat-3) (V:G=A+(y+3).toNat-3) (R:3<=A+(x+3).toNat) (O:3<=A+(y+3).toNat) (N:H<=8) (U:G<=8) (J:∀a b c,a+b+c<=4->B.get a b c<2^18) (I:∀a b c,a+b+c<=4->C.get a b c<2^18): ((EC B s*D9 C A)/Il (H+9*G))%1099511627776=D0 B C s x y z:=by
 let F1:VT:=λ _=>Vec26.ofFn λ _=>B;let F2:VT:=λ _=>Vec26.ofFn λ _=>C
 have F:=RC F1 F2 s P x y z e Y d 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
   (λ _ a b c h=>by dsimp only[F1];rw[Xc _ (by decide)];exact J a b c h)
   (λ _ a b c h=>by dsimp only[F2];rw[Xc _ (by decide)];exact I a b c h)
 have K:(2:ℕ)^18<2^40:=XK (by decide) (by decide)
 have X:GV (BU F1) 0 0 s=EC B s:=by
   rw[Ij F1 0 0 s (by decide) (by decide) P (λ _ a b c h=>by dsimp only[F1];rw[Xc _ (by decide)];exact lt_trans (J a b c (by omega)) K)]
   dsimp only[F1];rw[Xc _ (by decide)]
 have Z:GV (CQ F2) 0 0 A=D9 C A:=by
   rw[Ik F2 0 0 A (by decide) (by decide) E (λ _ a b c h=>by dsimp only[F2];rw[Xc _ (by decide)];exact lt_trans (I a b c (by omega)) K)]
   dsimp only[F2];rw[Xc _ (by decide)]
 have D {u v:ℕ} (h:u<=v):Nat.ble u v=true:=Nat.ble_eq.mpr h;dsimp only[F1,F2]at F;rw[Xc _ (by decide),Xc _ (by decide)]at F
 have Q:Ms (BU F1) (CQ F2) s (x+3).toNat (y+3).toNat (x+y+z+9).toNat 0 0 0 0 =
     if Nat.beq (EC B s) 0=true then 0 else if Nat.beq (D9 C A) 0=true then 0 else
     ((EC B s*D9 C A)/Il (H+9*G))%1099511627776:=by
   unfold Ms;simp only[Vo,Vn,Vp,D M,<-T,D E,D R,D O,<-S,<-V,D N,D U,↓reduceIte,X,Z];rfl
 rw[Q]at F;change _=D0 B C s x y z at F;rw[<-F];by_cases L:EC B s=0
 · simp[L,XA]
 · by_cases W:D9 C A=0
   · simp[L,W,XA]
   · simp only[Bool.eq_false_iff.mpr λ h=>L (Nat.beq_eq.mp h),Bool.eq_false_iff.mpr λ h=>W (Nat.beq_eq.mp h),Va,↓reduceIte]
lemma I5(N K G R H I O S:Tet) (Q J L M:Bool) (Z:G8 N K G R Q J) (g:G8 H I O S L M) (s:ℕ) (j:s<=4) (x y z:ℤ) (C E B D:Bool): (D0 (Fd N K G R Q J C E) (Fd H I O S L M B D) s x y z:ℤ) = if (!C||Q)&&(!E||J)&&(!B||L)&&(!D||M) then FB (λ a b c d=>D0 (match a,b with | false,false=>N | true,false=>K | false,true=>G | true,true=>R) (match c,d with | false,false=>H | true,false=>I | false,true=>O | true,true=>S) s x y z) C E B D else 0:=by
 let P (a b c:Fin 5):=a.1+b.1+c.1=s/\0<=(a.1:ℤ)-x/\0<=(b.1:ℤ)-y/\0<=(c.1:ℤ)-z/\((a.1:ℤ)-x)+((b.1:ℤ)-y)+((c.1:ℤ)-z)<=4
 have F (T U:Tet):(D0 T U s x y z:ℤ) = ∑a:Fin 5,∑b:Fin 5,∑c:Fin 5,
     if P a b c then (T.get a.1 b.1 c.1:ℤ)*(U.get ((c.1:ℤ)-z).toNat ((b.1:ℤ)-y).toNat ((a.1:ℤ)-x).toNat:ℤ) else 0:=by
   simp only[D0,P,Vs,Wq,Nat.cast_mul,Vq]
 by_cases A:((!C||Q)&&(!E||J)&&(!B||L)&&(!D||M))=true
 · simp only[VK A];simp only[Vb]at A;have X:((!C||Q)&&(!E||J))=true:=by simp[A.1.1.1,A.1.1.2]
   have Y:((!B||L)&&(!D||M))=true:=by simp[A.1.2,A.2]
   rw[F,FB];simp only[V2,F];simp only[mul_sum,<-V6,<-WT,WL];have W (q:Bool) (f:Fin 5->Fin 5->Fin 5->ℤ):(if q=true then ∑a,∑b,∑c,f a b c else 0) = ∑a,∑b,∑c,if q=true then f a b c else 0:=by cases q<;>simp
   simp only[W,<-V6];refine V3 rfl λ a _=>V3 rfl λ b _=>V3 rfl λ c _=>?_;by_cases V:P a b c
   · simp only[VK V]
     rw[IM N K G R Q J Z C E a.1 b.1 c.1 (by omega),
        IM H I O S L M g B D _ _ _ (by omega),VK X,VK Y]
     cases C<;>cases E<;>cases B<;>cases D <;>
       simp only[Bool.not_false,Bool.not_true,Vf,Vg,XH,Bool.and_true,XO,XL,XB,Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,Va,one_mul,neg_mul,VV,VU]<;>ring
   · simp only[VJ V];cases C<;>cases E<;>cases B<;>cases D<;>simp
 · simp only[VJ A];rw[F];refine WK λ a _=>WK λ b _=>WK λ c _=>?_;by_cases V:P a b c
   · simp only[VK V]
     rw[IM N K G R Q J Z C E a.1 b.1 c.1 (by omega),
        IM H I O S L M g B D _ _ _ (by omega)]
     by_cases i:((!C||Q)&&(!E||J))=true
     · have e:¬(((!B||L)&&(!D||M))=true):=λ h=>A (by simp_all)
       simp[e]
     · simp[i]
   · simp[VJ V]
lemma Qt(C:List (Bool×Bool)) (q:1<=C.length) (L B R A:Fin 8) (m n:Bool) (hL:(B.1&&&D7 L.1)=B.1) (hR:(A.1&&&D7 R.1)=A.1) (u:m=true->((B.1|||4)&&&D7 L.1)=(B.1|||4)) (t:n=true->((A.1|||4)&&&D7 R.1)=(A.1|||4)):
  let F:VT:=λ l=>JO l C;let z:=Cr L.1 B.1;let y:=Cr L.1 (B.1|||4);let k:=Cr R.1 A.1;let s:=Cr R.1 (A.1|||4)
  G8 (B3 (F ⟨z,DZ ..⟩) (Bx k) (Bw k))
      (B3 (F ⟨y,DZ ..⟩) (Bx k) (Bw k))
      (B3 (F ⟨z,DZ ..⟩) (Bx s) (Bw s))
      (B3 (F ⟨y,DZ ..⟩) (Bx s) (Bw s)) m n:=by
 classical
 dsimp only;intro a b c o;have N:(B.1|||4)<8:=(by decide:∀x:Fin 8,(x.1|||4)<8) B
 have O:(A.1|||4)<8:=(by decide:∀x:Fin 8,(x.1|||4)<8) A
 have Y:∀x:Fin 8,∀r:Fin 3,BW (x.1|||4) r.1=(BW x.1 r.1||(r==2)):=by decide
 have d (U V:Fin 8) (W T:Fin C.length->Bool) (S:Fin 3->Fin C.length->Bool):
    E7 2 L ⟨U.1|||4,(by decide:∀x:Fin 8,(x.1|||4)<8) U⟩ R V W T S ↔
    E7 2 L U R V W T S/\S 2 ⟨0,by omega⟩=BW L.1 2:=by
  simp only[E7,Y,Vj,VI];constructor
  · rintro⟨I,H,K,M⟩;exact⟨⟨λ r J=>I r (Or.inl J),H,K,M⟩,I 2 (Or.inr rfl) (by omega)⟩
  · rintro⟨⟨I,H,K,M⟩,h0⟩;refine⟨λ r J X=>?_,H,K,M⟩
    rcases J with J | rfl;exact I r J X;exact h0
 have f (U V:Fin 8) (W T:Fin C.length->Bool) (S:Fin 3->Fin C.length->Bool):
    E7 2 L U R ⟨V.1|||4,(by decide:∀x:Fin 8,(x.1|||4)<8) V⟩ W T S ↔
    E7 2 L U R V W T S/\S 2 ⟨C.length-1,by omega⟩=BW R.1 2:=by
  simp only[E7,Y,Vj,VI];constructor
  · rintro⟨I,H,K,M⟩;exact⟨⟨I,λ r J=>H r (Or.inl J),K,M⟩,H 2 (Or.inr rfl) (by omega)⟩
  · rintro⟨⟨I,H,K,M⟩,h0⟩;refine⟨I,λ r J X=>?_,K,M⟩
    rcases J with J | rfl;exact H r J X;exact h0
 have p:Bx (Cr L.1 B.1)=L.1/\Bw (Cr L.1 B.1)=B.1:=FA L.1 B.1 L.isLt B.isLt hL;have i:Bx (Cr R.1 A.1)=R.1/\Bw (Cr R.1 A.1)=A.1:=FA R.1 A.1 R.isLt A.isLt hR;let W:Fin C.length->Bool:=λ j=>(C[j.1]'j.isLt).1;let T:Fin C.length->Bool:=λ j=>(C[j.1]'j.isLt).2;let D (S:Fin 3->Fin C.length->Bool):=E7 2 L B R A W T S/\Db S 0=a/\Db S 1=b/\Db S 2=c;let P (S:Fin 3->Fin C.length->Bool):=S 2 ⟨0,by omega⟩=BW L.1 2
 let Q (S:Fin 3->Fin C.length->Bool):=S 2 ⟨C.length-1,by omega⟩=BW R.1 2
 have g:(B3 (JO ⟨Cr L.1 B.1,DZ ..⟩ C) (Bx (Cr R.1 A.1)) (Bw (Cr R.1 A.1))).get a b c =
    (univ.filter D).card:=by
  dsimp only[JO];rw[p.1,p.2,i.1,i.2];exact FJ 2 L B R A C q a b c o
 have Z (E:m=true):(B3 (JO ⟨Cr L.1 (B.1|||4),DZ ..⟩ C) (Bx (Cr R.1 A.1)) (Bw (Cr R.1 A.1))).get a b c =
    (univ.filter λ S=>D S/\P S).card:=by
  have e:Bx (Cr L.1 (B.1|||4))=L.1/\Bw (Cr L.1 (B.1|||4))=(B.1|||4):=FA L.1 (B.1|||4) L.isLt N (u E);dsimp only[JO];rw[e.1,e.2,i.1,i.2,FJ 2 L ⟨B.1|||4,N⟩ R A C q a b c o];congr 1;ext S;simp only[V4,V5,VD,D,P,d];tauto
 have v (G:n=true):(B3 (JO ⟨Cr L.1 B.1,DZ ..⟩ C) (Bx (Cr R.1 (A.1|||4))) (Bw (Cr R.1 (A.1|||4)))).get a b c =
    (univ.filter λ S=>D S/\Q S).card:=by
  have d1:Bx (Cr R.1 (A.1|||4))=R.1/\Bw (Cr R.1 (A.1|||4))=(A.1|||4):=FA R.1 (A.1|||4) R.isLt O (t G);dsimp only[JO];rw[p.1,p.2,d1.1,d1.2,FJ 2 L B R ⟨A.1|||4,O⟩ C q a b c o];congr 1;ext S;simp only[V4,V5,VD,D,Q,f];tauto
 have w (E:m=true) (G:n=true):(B3 (JO ⟨Cr L.1 (B.1|||4),DZ ..⟩ C) (Bx (Cr R.1 (A.1|||4))) (Bw (Cr R.1 (A.1|||4)))).get a b c =
    (univ.filter λ S=>D S/\P S/\Q S).card:=by
  have e:Bx (Cr L.1 (B.1|||4))=L.1/\Bw (Cr L.1 (B.1|||4))=(B.1|||4):=FA L.1 (B.1|||4) L.isLt N (u E);have d1:Bx (Cr R.1 (A.1|||4))=R.1/\Bw (Cr R.1 (A.1|||4))=(A.1|||4):=FA R.1 (A.1|||4) R.isLt O (t G);dsimp only[JO];rw[e.1,e.2,d1.1,d1.2,FJ 2 L ⟨B.1|||4,N⟩ R ⟨A.1|||4,O⟩ C q a b c o];congr 1;ext S;simp only[V4,V5,VD,D,P,Q,d,f];tauto
 refine⟨λ E=>by rw[g,Z E];exact Wc λ _ h=>by simp_all,
     λ G=>by rw[g,v G];exact Wc λ _ h=>by simp_all,
     λ E G=>⟨?_,by rw[Z E,w E G];exact Wc λ _ h=>by simp_all⟩⟩
 rw[g,Z E,v G,w E G];simp only[WH,<-V6];exact sum_le_sum λ S _=>by by_cases hb:D S<;>by_cases hp:P S<;>by_cases hq:Q S<;>simp[hb,hp,hq]
lemma J4(L:Q5) (P:∀sp∈L,1<=sp.length) (C B cR A:Fin 8) (K I:Bool) (Q:(B.1&&&D7 C.1)=B.1) (O:(A.1&&&D7 cR.1)=A.1) (M:K=true->((B.1|||4)&&&D7 C.1)=(B.1|||4)) (J:I=true->((A.1|||4)&&&D7 cR.1)=(A.1|||4)): G8 (B3 (ES L ⟨Cr C.1 B.1,DZ ..⟩) (Bx (Cr cR.1 A.1)) (Bw (Cr cR.1 A.1))) (B3 (ES L ⟨Cr C.1 (B.1|||4),DZ ..⟩) (Bx (Cr cR.1 A.1)) (Bw (Cr cR.1 A.1))) (B3 (ES L ⟨Cr C.1 B.1,DZ ..⟩) (Bx (Cr cR.1 (A.1|||4))) (Bw (Cr cR.1 (A.1|||4)))) (B3 (ES L ⟨Cr C.1 (B.1|||4),DZ ..⟩) (Bx (Cr cR.1 (A.1|||4))) (Bw (Cr cR.1 (A.1|||4)))) K I:=by
 induction L with
 | nil=>intro a b c _;simp[ES,CJ,Hx,Xh]
 | cons sp sps ih =>
  intro a b c N;have G:=Qt sp (P sp Uu) C B cR A K I Q O M J a b c N;have H:=ih (λ x R=>P x (Ut _ R)) a b c N
  have D (i:Fin 26) (j:ℕ):(B3 (ES (sp :: sps) i) (Bx j) (Bw j)).get a b c =
    (B3 (JO i sp) (Bx j) (Bw j)).get a b c +
    (B3 (ES sps i) (Bx j) (Bw j)).get a b c:=by
   simp only[ES,Uq,CJ,IH,Xg]
  dsimp only at G H ⊢
  rw[D ⟨Cr C.1 B.1,DZ ..⟩ (Cr cR.1 A.1),
    D ⟨Cr C.1 (B.1|||4),DZ ..⟩ (Cr cR.1 A.1),
    D ⟨Cr C.1 B.1,DZ ..⟩ (Cr cR.1 (A.1|||4)),
    D ⟨Cr C.1 (B.1|||4),DZ ..⟩ (Cr cR.1 (A.1|||4))]
  refine⟨λ E=>by have:=G.1 E;have:=H.1 E;omega,
      λ F=>by have:=G.2.1 F;have:=H.2.1 F;omega,
      λ E F=>by have:=G.2.2 E F;have:=H.2.2 E F;omega⟩
lemma KZ(u:ℕ) (A:u<8):Da (u|||1)=Da u|||4 :=
 (by decide:∀x:Fin 8,Da (x.1|||1)=Da x.1|||4) ⟨u,A⟩
lemma My(u:ℕ) (h:u<4):Nat.add u 4=u|||4:=by interval_cases u<;>decide
lemma Mz(u:ℕ) (h:u=0\/u=2\/u=4\/u=6):Nat.add u 1=u|||1:=by rcases h with rfl | rfl | rfl | rfl<;>decide
lemma R0(f:Bool->Bool->Bool->Bool->ℕ) (w x y z:Bool): FB (λ a b c d=>f a c b d) w x y z=FB f w y x z:=by simp only[FB,V2];cases w<;>cases x<;>cases y<;>cases z<;>simp<;>ring
lemma OM(E F D C:S4) (H I G neg:ℕ) (fH fV:Bool->Bool->Bool->Bool->ℕ) (B:∀w x y z,(((match w,x with | false,false=>E.s00 | true,false=>E.s10 | false,true=>E.s01 | true,true=>E.s11) * (match y,z with | false,false=>F.s00 | true,false=>F.s10 | false,true=>F.s01 | true,true=>F.s11))/H)%1099511627776=fH w x y z) (A:∀w x y z,(((match w,y with | false,false=>D.s00 | true,false=>D.s10 | false,true=>D.s01 | true,true=>D.s11) * (match x,z with | false,false=>C.s00 | true,false=>C.s10 | false,true=>C.s01 | true,true=>C.s11))/I)%1099511627776=fV w x y z): FH (KY E F D C H I (Nat.add G (fH false false false false*fV false false false false)) neg) = ((G:ℤ)-neg) + ∑w:Bool,∑x:Bool,∑y:Bool,∑z:Bool, (if (w.toNat+x.toNat+y.toNat+z.toNat)%2=0 then (1:ℤ) else -1)*(fH w x y z:ℤ)*(fV w x y z:ℤ):=by
 rcases E with⟨U,O,X,P⟩;rcases F with⟨L,M,T,W⟩;rcases D with⟨V,J,K,R⟩;rcases C with⟨Y,S,N,Q⟩;dsimp only[KY];simp only[Rz,Mx,FH,Vo]
 rw[B true true false false,A true true false false,B true false true false,A true false true false,
   B false true true false,A false true true false,B true false false true,A true false false true,
   B false true false true,A false true false true,B false false true true,A false false true true,
   B true true true true,A true true true true,B true false false false,A true false false false,
   B false true false false,A false true false false,B false false true false,A false false true false,
   B true true true false,A true true true false,B false false false true,A false false false true,
   B true true false true,A true true false true,B true false true true,A true false true true,
   B false true true true,A false true true true]
 simp only[V2,XL,XB,Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,one_mul,neg_mul];push_cast;ring
lemma TA{α} (E D B A C F:Bool) (x y:α) (h:¬(E=true/\D=true/\B=true/\A=true/\C=true/\F=true)): (if E then if D then if B then if A then if C then if F then x else y else y else y else y else y else y)=y:=by cases E<;>cases D<;>cases B<;>cases A<;>cases C<;>cases F<;>simp_all
lemma Ng(F1 F2 t F4:VT) (h1:Fw F1) (h2:Fw F2) (h3:Fw t) (h4:Fw F4) (X Y c2 Z:Bool) (l0 l1 p r1 j r L R l q M P K W H J:ℕ) (AO:l0<26) (Ag:l1<26) (Ay:p<26) (BQ:r1<26) (n:j<26) (AG:r<26) (Al:L<26) (A8:R<26) (m:l<26) (AK:q<26) (Aj:M<26) (A2:P<26) (Q:K<26) (o:W<26) (AV:H<26) (Ax:J<26) (Ao:G8 (B3 (F1 ⟨l0,AO⟩) (Bx p) (Bw p)) (B3 (F1 ⟨l1,Ag⟩) (Bx p) (Bw p)) (B3 (F1 ⟨l0,AO⟩) (Bx r1) (Bw r1)) (B3 (F1 ⟨l1,Ag⟩) (Bx r1) (Bw r1)) X Y) (Ai:G8 (B3 (F2 ⟨j,n⟩) (Bx L) (Bw L)) (B3 (F2 ⟨r,AG⟩) (Bx L) (Bw L)) (B3 (F2 ⟨j,n⟩) (Bx R) (Bw R)) (B3 (F2 ⟨r,AG⟩) (Bx R) (Bw R)) c2 Z) (An:G8 (B3 (t ⟨l,m⟩) (Bx M) (Bw M)) (B3 (t ⟨q,AK⟩) (Bx M) (Bw M)) (B3 (t ⟨l,m⟩) (Bx P) (Bw P)) (B3 (t ⟨q,AK⟩) (Bx P) (Bw P)) X c2) (Ah:G8 (B3 (F4 ⟨K,Q⟩) (Bx H) (Bw H)) (B3 (F4 ⟨W,o⟩) (Bx H) (Bw H)) (B3 (F4 ⟨K,Q⟩) (Bx J) (Bw J)) (B3 (F4 ⟨W,o⟩) (Bx J) (Bw J)) Y Z) (C D F A B E:ℤ) (A1 : -3<=C/\C<=3) (A0 : -3<=D/\D<=3) (BA : -3<=F/\F<=3) (A9 : -3<=A/\A<=3) (Az : -3<=B/\B<=3) (A6 : -3<=E/\E<=3) (I G:ℕ) (Ap:I<=4) (Aq:G<=4) (pos neg:ℕ):
   let Bd:=IL (Dp (BU F1)) (Dp (CQ F2)) (Dp (BU t)) (Dp (CQ F4)) X Y c2 Z
     l0 l1 p r1 j r L R (C+3).toNat (D+3).toNat (C+D+F+9).toNat
     l q M P K W H J (A+3).toNat (B+3).toNat (A+B+E+9).toNat
     I G pos neg
   FH Bd=((pos:ℤ)-neg) +
     ∑w:Bool,∑x:Bool,∑y:Bool,∑z:Bool,
      if ((!w||X)&&(!x||Y)&&(!y||c2)&&(!z||Z))=true then
       (if (w.toNat+x.toNat+y.toNat+z.toNat)%2=0 then (1:ℤ) else -1) *
        FB (λ e i f g=>D5 F1 F2 (if e then l1 else l0) (if i then r1 else p) (if f then r else j) (if g then R else L) C D F I) w x y z *
        FB (λ e i f g=>D5 t F4 (if e then q else l) (if f then P else M) (if i then W else K) (if g then J else H) A B E G) w x y z
      else 0:=by
 set V:=B3 (F1 ⟨l0,AO⟩) (Bx p) (Bw p);set AX:=B3 (F1 ⟨l1,Ag⟩) (Bx p) (Bw p);set Aa:=B3 (F1 ⟨l0,AO⟩) (Bx r1) (Bw r1);set Ae:=B3 (F1 ⟨l1,Ag⟩) (Bx r1) (Bw r1);set S:=B3 (F2 ⟨j,n⟩) (Bx L) (Bw L);set AW:=B3 (F2 ⟨r,AG⟩) (Bx L) (Bw L);set Ac:=B3 (F2 ⟨j,n⟩) (Bx R) (Bw R);set AY:=B3 (F2 ⟨r,AG⟩) (Bx R) (Bw R);set O:=B3 (t ⟨l,m⟩) (Bx M) (Bw M);set AM:=B3 (t ⟨q,AK⟩) (Bx M) (Bw M);set AF:=B3 (t ⟨l,m⟩) (Bx P) (Bw P);set AL:=B3 (t ⟨q,AK⟩) (Bx P) (Bw P);set N:=B3 (F4 ⟨K,Q⟩) (Bx H) (Bw H);set AN:=B3 (F4 ⟨W,o⟩) (Bx H) (Bw H);set AH:=B3 (F4 ⟨K,Q⟩) (Bx J) (Bw J);set AJ:=B3 (F4 ⟨W,o⟩) (Bx J) (Bw J);let MH:=Fd V AX Aa Ae X Y;let NH:=Fd S AW Ac AY c2 Z;let MV:=Fd O AM AF AL X c2;let NV:=Fd N AN AH AJ Y Z;let fH (e i f g:Bool):=(D5 F1 F2 (if e then l1 else l0) (if i then r1 else p) (if f then r else j) (if g then R else L) C D F I);let fV (e i f g:Bool):=(D5 t F4 (if e then q else l) (if f then P else M) (if i then W else K) (if g then J else H) A B E G)
 have Bf (e i f g:Bool):D5 F1 F2 (if e then l1 else l0) (if i then r1 else p) (if f then r else j) (if g then R else L) C D F I =
     D0 (match e,i with | false,false=>V | true,false=>AX | false,true=>Aa | true,true=>Ae)
         (match f,g with | false,false=>S | true,false=>AW | false,true=>Ac | true,true=>AY) I C D F:=by
   cases e<;>cases i<;>cases f<;>cases g<;>simp only[D5,Va,↓reduceIte,AO,Ag,Ay,BQ,n,AG,Al,A8,↓reduceDIte,V,AX,Aa,Ae,S,AW,Ac,AY]
 have Bc (e i f g:Bool):D5 t F4 (if e then q else l) (if f then P else M) (if i then W else K) (if g then J else H) A B E G =
     D0 (match e,f with | false,false=>O | true,false=>AM | false,true=>AF | true,true=>AL)
         (match i,g with | false,false=>N | true,false=>AN | false,true=>AH | true,true=>AJ) G A B E:=by
   cases e<;>cases i<;>cases f<;>cases g<;>simp only[D5,Va,↓reduceIte,m,AK,Aj,A2,Q,o,AV,Ax,↓reduceDIte,O,AM,AF,AL,N,AN,AH,AJ]
 have Bg (w x y z:Bool):(D0 (MH w x) (NH y z) I C D F:ℤ) =
     if (!w||X)&&(!x||Y)&&(!y||c2)&&(!z||Z) then
      FB fH w x y z
     else 0:=by
   have hf:fH =
      (λ a b c d=>D0 (match a,b with | false,false=>V | true,false=>AX | false,true=>Aa | true,true=>Ae)
                  (match c,d with | false,false=>S | true,false=>AW | false,true=>Ac | true,true=>AY) I C D F):=
     funext λ e=>funext λ i=>funext λ f=>funext λ g=>Bf e i f g
   rw[hf];exact I5 V AX Aa Ae S AW Ac AY X Y c2 Z Ao Ai I Ap C D F w x y z
 have Be (w x y z:Bool):(D0 (MV w y) (NV x z) G A B E:ℤ) =
     if (!w||X)&&(!x||Y)&&(!y||c2)&&(!z||Z) then
      FB fV w x y z
     else 0:=by
   have Bi:FB fV w x y z =
      FB (λ a b c d=>D0 (match a,b with | false,false=>O | true,false=>AM | false,true=>AF | true,true=>AL)
                    (match c,d with | false,false=>N | true,false=>AN | false,true=>AH | true,true=>AJ) G A B E) w y x z:=by
     have hf:fV =
       (λ a c b d=>D0 (match a,b with | false,false=>O | true,false=>AM | false,true=>AF | true,true=>AL)
                   (match c,d with | false,false=>N | true,false=>AN | false,true=>AH | true,true=>AJ) G A B E):=
      funext λ e=>funext λ i=>funext λ f=>funext λ g=>Bc e i f g
     rw[hf];exact R0 _ w x y z
   rw[I5 O AM AF AL N AN AH AJ X c2 Y Z An Ah G Aq A B E w y x z,Bi]
   have hb:((!w||X)&&(!y||c2)&&(!x||Y)&&(!z||Z))=((!w||X)&&(!x||Y)&&(!y||c2)&&(!z||Z)):=by cases w<;>cases x<;>cases y<;>cases z<;>cases X<;>cases Y<;>cases c2<;>cases Z<;>rfl
   rw[hb]
 have Bb:(∑w:Bool,∑x:Bool,∑y:Bool,∑z:Bool,
      if ((!w||X)&&(!x||Y)&&(!y||c2)&&(!z||Z))=true then
       (if (w.toNat+x.toNat+y.toNat+z.toNat)%2=0 then (1:ℤ) else -1) *
        FB fH w x y z *
        FB fV w x y z
      else 0) =
     ∑w:Bool,∑x:Bool,∑y:Bool,∑z:Bool,
      (if (w.toNat+x.toNat+y.toNat+z.toNat)%2=0 then (1:ℤ) else -1) *
       (D0 (MH w x) (NH y z) I C D F:ℤ)*(D0 (MV w y) (NV x z) G A B E:ℤ):=by
   refine V3 rfl λ w _=>V3 rfl λ x _=>V3 rfl λ y _=>V3 rfl λ z _=>?_;rw[Bg w x y z,Be w x y z];by_cases ha:((!w||X)&&(!x||Y)&&(!y||c2)&&(!z||Z))=true<;>simp[ha]
 dsimp only;rw[Bb]
 have AD (h0:D0 V S I C D F=0):
     (∑w:Bool,∑x:Bool,∑y:Bool,∑z:Bool,
      (if (w.toNat+x.toNat+y.toNat+z.toNat)%2=0 then (1:ℤ) else -1) *
       (D0 (MH w x) (NH y z) I C D F:ℤ)*(D0 (MV w y) (NV x z) G A B E:ℤ))=0 :=
   WK λ w _=>WK λ x _=>WK λ y _=>WK λ z _=>by
     have:D0 (MH w x) (NH y z) I C D F=0 :=
      Nat.eq_zero_of_le_zero ((OL (Gs _ _ _ _ _ _ Ao w x) (Gs _ _ _ _ _ _ Ai y z) Ap).trans_eq h0)
     simp[this]
 have AC (h0:D0 O N G A B E=0):
     (∑w:Bool,∑x:Bool,∑y:Bool,∑z:Bool,
      (if (w.toNat+x.toNat+y.toNat+z.toNat)%2=0 then (1:ℤ) else -1) *
       (D0 (MH w x) (NH y z) I C D F:ℤ)*(D0 (MV w y) (NV x z) G A B E:ℤ))=0 :=
   WK λ w _=>WK λ x _=>WK λ y _=>WK λ z _=>by
     have:D0 (MV w y) (NV x z) G A B E=0 :=
      Nat.eq_zero_of_le_zero ((OL (Gs _ _ _ _ _ _ An w y) (Gs _ _ _ _ _ _ Ah x z) Aq).trans_eq h0)
     simp[this]
 have As (T U:Tet) (s:ℕ) (x y z:ℤ) (hx : -3<=x/\x<=3) (hy : -3<=y/\y<=3) (hz : -3<=z/\z<=3)
     (hbad:¬((x+y+z+9).toNat<=s+9/\s+9-(x+y+z+9).toNat<=4 /\
          3<=(s+9-(x+y+z+9).toNat)+(x+3).toNat /\
          3<=(s+9-(x+y+z+9).toNat)+(y+3).toNat /\
          (s+9-(x+y+z+9).toNat)+(x+3).toNat-3<=8 /\
          (s+9-(x+y+z+9).toNat)+(y+3).toNat-3<=8)):
     D0 T U s x y z=0 :=
   WK λ a _=>WK λ b _=>WK λ c _=>VJ λ hc=>hbad (by omega)
 have bm {u v:ℕ} (h:u<=v):Nat.ble u v=true:=Nat.ble_eq.mpr h;have bF {u v:ℕ} (h:¬u<=v):Nat.ble u v=false:=Bool.eq_false_iff.mpr λ h'=>h (Nat.ble_eq.mp h');unfold IL;simp only[Vo,Vn,Vp]
 by_cases hH:(C+D+F+9).toNat<=I+9/\I+9-(C+D+F+9).toNat<=4 /\
     3<=(I+9-(C+D+F+9).toNat)+(C+3).toNat /\
     3<=(I+9-(C+D+F+9).toNat)+(D+3).toNat /\
     (I+9-(C+D+F+9).toNat)+(C+3).toNat-3<=8 /\
     (I+9-(C+D+F+9).toNat)+(D+3).toNat-3<=8
 · rcases hH with⟨BF,Aw,BK,BS,BN,BT⟩;simp only[bm BF,bm Aw,bm BK,bm BS,bm BN,bm BT,↓reduceIte]
   by_cases hV:(A+B+E+9).toNat<=G+9/\G+9-(A+B+E+9).toNat<=4 /\
      3<=(G+9-(A+B+E+9).toNat)+(A+3).toNat /\
      3<=(G+9-(A+B+E+9).toNat)+(B+3).toNat /\
      (G+9-(A+B+E+9).toNat)+(A+3).toNat-3<=8 /\
      (G+9-(A+B+E+9).toNat)+(B+3).toNat-3<=8
   · rcases hV with⟨BH,Av,BJ,BP,BC,BR⟩;simp only[bm BH,bm Av,bm BJ,bm BP,bm BC,bm BR,↓reduceIte];set Ab:=I+9-(C+D+F+9).toNat;set A7:=Ab+(C+3).toNat-3;set A4:=Ab+(D+3).toNat-3;set AZ:=G+9-(A+B+E+9).toNat;set A3:=AZ+(A+3).toNat-3;set A5:=AZ+(B+3).toNat-3
     rw[Gq F1 h1 l0 p I AO Ay Ap,Gr F2 h2 j L Ab n Al Aw,
       Gq t h3 l M G m Aj Aq,Gr F4 h4 K H AZ Q AV Av]
     have At (w x y z:Bool):((EC (MH w x) I*D9 (NH y z) Ab)/Il (A7+9*A4))%1099511627776=D0 (MH w x) (NH y z) I C D F :=
      Jk _ _ I Ab A7 A4 C D F Ap A1 A0 BA rfl Aw BF rfl rfl BK BS BN BT
       (λ a b c hs=>lt_of_le_of_lt (Gs _ _ _ _ _ _ Ao w x a b c hs) (h1 ⟨l0,AO⟩ ⟨p,Ay⟩ a b c hs))
       (λ a b c hs=>lt_of_le_of_lt (Gs _ _ _ _ _ _ Ai y z a b c hs) (h2 ⟨j,n⟩ ⟨L,Al⟩ a b c hs))
     have Ar (w x y z:Bool):((EC (MV w y) G*D9 (NV x z) AZ)/Il (A3+9*A5))%1099511627776=D0 (MV w y) (NV x z) G A B E :=
      Jk _ _ G AZ A3 A5 A B E Aq A9 Az A6 rfl Av BH rfl rfl BJ BP BC BR
       (λ a b c hs=>lt_of_le_of_lt (Gs _ _ _ _ _ _ An w y a b c hs) (h3 ⟨l,m⟩ ⟨M,Aj⟩ a b c hs))
       (λ a b c hs=>lt_of_le_of_lt (Gs _ _ _ _ _ _ Ah x z a b c hs) (h4 ⟨K,Q⟩ ⟨H,AV⟩ a b c hs))
     have AI:=At false false false false;have AE:=Ar false false false false;dsimp only[MH,NH,MV,NV,Fd]at AI AE;have BG (k:ℕ):Il k≠0:=by unfold Il;exact Nat.ne_of_gt (pow_pos Ws _)
     cases BM:EC V I with
     | zero=>simp only[BM,XI,XP,XQ]at AI;rw[AD AI.symm,VU];rfl
     | succ ph00' =>
      cases BD:D9 S Ab with
      | zero=>simp only[BD,Nat.mul_zero,XP,XQ]at AI;rw[AD AI.symm,VU];rfl
      | succ qh00' =>
       cases BL:EC O G with
       | zero=>simp only[BL,XI,XP,XQ]at AE;rw[AC AE.symm,VU];rfl
       | succ pv00' =>
        cases BE:D9 N AZ with
        | zero=>simp only[BE,Nat.mul_zero,XP,XQ]at AE;rw[AC AE.symm,VU];rfl
        | succ qv00' =>
         cases BI:Il (A7+9*A4) with
         | zero=>exact absurd BI (BG _)
         | succ wH' =>
          cases BO:Il (A3+9*A5) with
          | zero=>exact absurd BO (BG _)
          | succ wV' =>
           dsimp only[Ln];have nd (a b:ℕ):Nat.div a b=a/b:=rfl;have nm (a b:ℕ):Nat.mod a b=a%b:=rfl;have nl (a b:ℕ):Nat.mul a b=a*b:=rfl;simp only[Nat.succ_eq_add_one,nd,nm,nl,<-BM,<-BD,<-BL,<-BE,<-BI,<-BO,AI,AE];cases Ak:D0 V S I C D F with
           | zero=>rw[AD Ak,VU];rfl
           | succ h00' =>
            cases Am:D0 O N G A B E with
            | zero=>rw[AC Am,VU];rfl
            | succ v00' =>
             dsimp only;by_cases Au:(!(X||Y||c2||Z))=true
             · simp only[Au,↓reduceIte,Mx,FH,Vo];have Bh:X=false/\Y=false/\c2=false/\Z=false:=by revert Au;cases X<;>cases Y<;>cases c2<;>cases Z<;>decide
               rcases Bh with⟨rfl,rfl,rfl,rfl⟩;simp only[V2,MH,NH,MV,NV,Fd,Va,↓reduceIte,XO,D0,Xh,VX,VY,VL,WL,Vq,XL,XB,Nat.reduceMod,Nat.reduceEqDiff,one_mul,VV,VU]
               rw[show ∑a:Fin 5,∑b:Fin 5,∑c:Fin 5,(if a.1+b.1+c.1=I/\0<=(a.1:ℤ)-C/\0<=(b.1:ℤ)-D/\0<=(c.1:ℤ)-F/\((a.1:ℤ)-C)+((b.1:ℤ)-D)+((c.1:ℤ)-F)<=4 then V.get a.1 b.1 c.1*S.get ((c.1:ℤ)-F).toNat ((b.1:ℤ)-D).toNat ((a.1:ℤ)-C).toNat else 0)=h00'.succ from Ak,
                 show ∑a:Fin 5,∑b:Fin 5,∑c:Fin 5,(if a.1+b.1+c.1=G/\0<=(a.1:ℤ)-A/\0<=(b.1:ℤ)-B/\0<=(c.1:ℤ)-E/\((a.1:ℤ)-A)+((b.1:ℤ)-B)+((c.1:ℤ)-E)<=4 then O.get a.1 b.1 c.1*N.get ((c.1:ℤ)-E).toNat ((b.1:ℤ)-B).toNat ((a.1:ℤ)-A).toNat else 0)=v00'.succ from Am]
               push_cast;ring
             · rw[VJ Au]
               rw[QX F1 h1 I Ap X Y l0 l1 p r1 AO Ag Ay BQ Ao,
                 QY F2 h2 Ab Aw c2 Z j r L R n AG Al A8 Ai,
                 QX t h3 G Aq X c2 l q M P m AK Aj A2 An,
                 QY F4 h4 AZ Av Y Z K W H J Q o AV Ax Ah]
               have BB:(h00'+1)*(v00'+1) =
                 (λ w x y z=>D0 (MH w x) (NH y z) I C D F) false false false false *
                 (λ w x y z=>D0 (MV w y) (NV x z) G A B E) false false false false:=by
                dsimp only[MH,NH,MV,NV,Fd];rw[Ak,Am]
               rw[BB]
               exact OM _ _ _ _ _ _ pos neg
                (λ w x y z=>D0 (MH w x) (NH y z) I C D F)
                (λ w x y z=>D0 (MV w y) (NV x z) G A B E)
                (λ w x y z=>by cases w<;>cases x<;>cases y<;>cases z<;>exact At _ _ _ _)
                (λ w x y z=>by cases w<;>cases x<;>cases y<;>cases z<;>exact Ar _ _ _ _)
   · rw[AC (As O N G A B E A9 Az A6 hV),VU];rw[TA _ _ _ _ _ _ _ _ (by simp only[Wp];exact hV)];rfl
 · rw[AD (As V S I C D F A1 A0 BA hH),VU];rw[TA _ _ _ _ _ _ _ _ (by simp only[Wp];exact hH)];rfl
lemma I6(A B C D:Q5) (hA:∀s∈A,1<=s.length) (hB:∀s∈B,1<=s.length) (hC:∀s∈C,1<=s.length) (hD:∀s∈D,1<=s.length) (Ah:Fw (ES A)) (AU:Fw (ES B)) (Ae:Fw (ES C)) (AS:Fw (ES D)) (sMC:ℕ) (q:DG): FH (Gg (Dp (BU (ES A))) (Dp (CQ (ES B))) (Dp (BU (ES C))) (Dp (CQ (ES D))) (E6 sMC q)) = eQ (ES A) (ES B) (ES C) (ES D) sMC q:=by
 have F m r:Cw m r<=3:=by unfold Cw;split<;>simp only[EJ,EF,EK,EH,EY,EI,EL,EM,EN]<;>omega
 have E m c:CT m c<=3:=by unfold CT;split<;>simp only[EJ,EF,EK,EH,EY,EI,EL,EM,EN]<;>omega
 have Oo t m:Dl t m<8:=by unfold Dl EJ EK EH EI EL EN;split_ifs<;>omega
 have Op t m:Dv t m<8:=by unfold Dv EJ EF EK EL EM EN;split_ifs<;>omega
 have ND t m:Dm t m<8:=by unfold Dm;dsimp only;split<;>split_ifs<;>omega
 have NE t m:D2 t m<8:=by unfold D2;dsimp only;split<;>split_ifs<;>omega
 rcases Jl 0 q.1 with⟨Aj,p,Ag,n⟩;rcases Jl 1 q.2.1 with⟨AX,v,Af,i⟩;rcases Jl 2 q.2.2.1 with⟨Ad,b,Ab,Z⟩;rcases Jl 3 q.2.2.2 with⟨AY,a,Aa,g⟩;dsimp only[Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 4).1=3 from rfl,Nat.reduceBEq,Bool.or_true,Bool.true_or,Bool.or_false,Bool.false_or,Bool.false_eq_true,↓reduceIte]at p n v i b Z a g;have I (c u:Fin 8) (h:(u.1&&&D7 c.1)=u.1):(Da u.1&&&D7 (Da c.1))=Da u.1:=He c u h
 have J (c u:Fin 8) (h:((u.1|||1)&&&D7 c.1)=(u.1|||1)):((Da u.1|||4)&&&D7 (Da c.1))=(Da u.1|||4):=by rw[<-KZ u.1 u.isLt];exact He c ⟨u.1|||1,(by decide:∀x:Fin 8,(x.1|||1)<8) u⟩ h
 have AM:=J4 A hA ⟨_,Oo 0 q.1.1⟩ ⟨_,ND 0 q.1.1⟩ ⟨_,Oo 1 q.2.1.1⟩ ⟨_,ND 1 q.2.1.1⟩ (Es 0 q.1.1) (Es 1 q.2.1.1) Aj AX p v
 have W:=J4 B hB ⟨_,FY _⟩ ⟨_,FY _⟩ ⟨_,FY _⟩ ⟨_,FY _⟩ (Es 2 q.2.2.1.1) (Es 3 q.2.2.2.1)
  (I ⟨_,Oo 2 q.2.2.1.1⟩ ⟨_,ND 2 q.2.2.1.1⟩ Ad) (I ⟨_,Oo 3 q.2.2.2.1⟩ ⟨_,ND 3 q.2.2.2.1⟩ AY)
  (λ h=>J ⟨_,Oo 2 q.2.2.1.1⟩ ⟨_,ND 2 q.2.2.1.1⟩ (b h)) (λ h=>J ⟨_,Oo 3 q.2.2.2.1⟩ ⟨_,ND 3 q.2.2.2.1⟩ (a h))
 have AJ:=J4 C hC ⟨_,Op 0 q.1.1⟩ ⟨_,NE 0 q.1.1⟩ ⟨_,Op 2 q.2.2.1.1⟩ ⟨_,NE 2 q.2.2.1.1⟩ (Es 0 q.1.1) (Es 2 q.2.2.1.1) Ag Ab n Z
 have T:=J4 D hD ⟨_,FY _⟩ ⟨_,FY _⟩ ⟨_,FY _⟩ ⟨_,FY _⟩ (Es 1 q.2.1.1) (Es 3 q.2.2.2.1)
  (I ⟨_,Op 1 q.2.1.1⟩ ⟨_,NE 1 q.2.1.1⟩ Af) (I ⟨_,Op 3 q.2.2.2.1⟩ ⟨_,NE 3 q.2.2.2.1⟩ Aa)
  (λ h=>J ⟨_,Op 1 q.2.1.1⟩ ⟨_,NE 1 q.2.1.1⟩ (i h)) (λ h=>J ⟨_,Op 3 q.2.2.2.1⟩ ⟨_,NE 3 q.2.2.2.1⟩ (g h))
 dsimp only[Gg,E6,eQ,DB]
 rw[My (Dm 0 q.1.1) (by simp only[Dm];split_ifs<;>omega),
   My (Dm 1 q.2.1.1) (by simp only[Dm];split_ifs<;>omega),
   Mz (Dm 2 q.2.2.1.1) (by simp only[Dm];split_ifs<;>omega),
   Mz (Dm 3 q.2.2.2.1) (by simp only[Dm];split_ifs<;>omega),
   My (D2 0 q.1.1) (by simp only[D2];split_ifs<;>omega),
   My (D2 2 q.2.2.1.1) (by simp only[D2];split_ifs<;>omega),
   Mz (D2 1 q.2.1.1) (by simp only[D2];split_ifs<;>omega),
   Mz (D2 3 q.2.2.2.1) (by simp only[D2];split_ifs<;>omega)]
 have e2:Da (Dm 2 q.2.2.1.1|||1)=Da (Dm 2 q.2.2.1.1)|||4:=KZ _ (ND 2 q.2.2.1.1);have e3:Da (Dm 3 q.2.2.2.1|||1)=Da (Dm 3 q.2.2.2.1)|||4:=KZ _ (ND 3 q.2.2.2.1);have AQ:Da (D2 1 q.2.1.1|||1)=Da (D2 1 q.2.1.1)|||4:=KZ _ (NE 1 q.2.1.1);have AW:Da (D2 3 q.2.2.2.1|||1)=Da (D2 3 q.2.2.2.1)|||4:=KZ _ (NE 3 q.2.2.2.1);rw[<-e2,<-e3]at W;rw[<-AQ,<-AW]at T;have AR:Nat.sub (Nat.add 3 (Cw q.2.2.1.1 0)) (Cw q.1.1 0)=(((Cw q.2.2.1.1 0:ℤ)-Cw q.1.1 0)+3).toNat:=by have:=F q.1.1 0;have:=F q.2.2.1.1 0;simp only[Vo,Vn];omega
 have AV:Nat.sub (Nat.add 3 (Cw q.2.2.1.1 1)) (Cw q.1.1 1)=(((Cw q.2.2.1.1 1:ℤ)-Cw q.1.1 1)+3).toNat:=by have:=F q.1.1 1;have:=F q.2.2.1.1 1;simp only[Vo,Vn];omega
 have Ai:Nat.sub (Nat.add 9 (C6 q.2.2.1.1)) (C6 q.1.1)=((((Cw q.2.2.1.1 0:ℤ)-Cw q.1.1 0)+((Cw q.2.2.1.1 1:ℤ)-Cw q.1.1 1)+((Cw q.2.2.1.1 2:ℤ)-Cw q.1.1 2))+9).toNat:=by have:=GC q.1.1;have:=GC q.2.2.1.1;have:=F q.1.1 0;have:=F q.1.1 1;have:=F q.1.1 2;have:=F q.2.2.1.1 0;have:=F q.2.2.1.1 1;have:=F q.2.2.1.1 2;simp only[Vo,Vn];omega
 have AZ:Nat.sub (Nat.add 3 (CT q.2.1.1 0)) (CT q.1.1 0)=(((CT q.2.1.1 0:ℤ)-CT q.1.1 0)+3).toNat:=by have:=E q.1.1 0;have:=E q.2.1.1 0;simp only[Vo,Vn];omega
 have AT:Nat.sub (Nat.add 3 (CT q.2.1.1 1)) (CT q.1.1 1)=(((CT q.2.1.1 1:ℤ)-CT q.1.1 1)+3).toNat:=by have:=E q.1.1 1;have:=E q.2.1.1 1;simp only[Vo,Vn];omega
 have Ac:Nat.sub (Nat.add 9 (C6 q.2.1.1)) (C6 q.1.1)=((((CT q.2.1.1 0:ℤ)-CT q.1.1 0)+((CT q.2.1.1 1:ℤ)-CT q.1.1 1)+((CT q.2.1.1 2:ℤ)-CT q.1.1 2))+9).toNat:=by have:=GD q.1.1;have:=GD q.2.1.1;have:=E q.1.1 0;have:=E q.1.1 1;have:=E q.1.1 2;have:=E q.2.1.1 0;have:=E q.2.1.1 1;have:=E q.2.1.1 2;simp only[Vo,Vn];omega
 rw[AR,AV,Ai,AZ,AT,Ac];let q0:=q.1.1;let G:=q.2.1.1;let q2:=q.2.2.1.1;let O:=q.2.2.2.1;let c0:=Es 0 q0;let c1:=Es 1 G;let c2:=Es 2 q2;let c3:=Es 3 O;let l0:=Cr (Dl 0 q0) (Dm 0 q0);let l1:=Cr (Dl 0 q0) (Dm 0 q0|||4);let r0:=Cr (Dl 1 G) (Dm 1 G);let r1:=Cr (Dl 1 G) (Dm 1 G|||4);let U:=Cr (Da (Dl 2 q2)) (Da (Dm 2 q2));let l:=Cr (Da (Dl 2 q2)) (Da (Dm 2 q2|||1));let e:=Cr (Da (Dl 3 O)) (Da (Dm 3 O));let X:=Cr (Da (Dl 3 O)) (Da (Dm 3 O|||1));let AA:=Cr (Dv 0 q0) (D2 0 q0);let V:=Cr (Dv 0 q0) (D2 0 q0|||4);let S:=Cr (Dv 2 q2) (D2 2 q2);let d:=Cr (Dv 2 q2) (D2 2 q2|||4);let j:=Cr (Da (Dv 1 G)) (Da (D2 1 G));let o:=Cr (Da (Dv 1 G)) (Da (D2 1 G|||1));let Y:=Cr (Da (Dv 3 O)) (Da (D2 3 O));let f:=Cr (Da (Dv 3 O)) (Da (D2 3 O|||1));let L:ℤ:=(Cw q2 0:ℤ)-Cw q0 0;let N:ℤ:=(Cw q2 1:ℤ)-Cw q0 1;let R:ℤ:=(Cw q2 2:ℤ)-Cw q0 2;let K:ℤ:=(CT G 0:ℤ)-CT q0 0;let M:ℤ:=(CT G 1:ℤ)-CT q0 1;let Q:ℤ:=(CT G 2:ℤ)-CT q0 2;set H:=Nat.sub (Nat.sub 4 (C6 q0)) sMC;have Ak:H<=4:=by dsimp only[H];simp only[Vn];omega
 have AF:∀k ≤ H+1,∀pos neg:ℕ,
   FH (HU (Dp (BU (ES A))) (Dp (CQ (ES B))) (Dp (BU (ES C))) (Dp (CQ (ES D)))
    c0 c1 c2 c3 l0 l1 r0 r1 U l e X (L+3).toNat (N+3).toNat (L+N+R+9).toNat
    AA V S d j o Y f (K+3).toNat (M+3).toNat (K+M+Q+9).toNat H k pos neg) =
   ((pos:ℤ)-neg) + ∑s∈range k,∑w:Bool,∑x:Bool,∑y:Bool,∑z:Bool,
    if ((!w||c0)&&(!x||c1)&&(!y||c2)&&(!z||c3))=true then
     (if (w.toNat+x.toNat+y.toNat+z.toNat)%2=0 then (1:ℤ) else -1) *
      FB (λ t0 t1 t2 t3=>D5 (ES A) (ES B) (if t0 then l1 else l0) (if t1 then r1 else r0) (if t2 then l else U) (if t3 then X else e) L N R s) w x y z *
      FB (λ t0 t1 t2 t3=>D5 (ES C) (ES D) (if t0 then V else AA) (if t2 then d else S) (if t1 then o else j) (if t3 then f else Y) K M Q (H-s)) w x y z
    else 0:=by
  intro k;induction k with
  | zero=>intro _ _ _;simp[HU,FH]
  | succ k ih =>
   intro hk pos neg;dsimp only[HU]
   set P:=IL (Dp (BU (ES A))) (Dp (CQ (ES B))) (Dp (BU (ES C))) (Dp (CQ (ES D)))
    c0 c1 c2 c3 l0 l1 r0 r1 U l e X (L+3).toNat (N+3).toNat (L+N+R+9).toNat
    AA V S d j o Y f (K+3).toNat (M+3).toNat (K+M+Q+9).toNat k (Nat.sub H k) pos neg
   have AB:=Ng (ES A) (ES B) (ES C) (ES D) Ah AU Ae AS c0 c1 c2 c3
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (DZ ..) (DZ ..) (DZ ..) (DZ ..) (DZ ..) (DZ ..) (DZ ..) (DZ ..)
    (DZ ..) (DZ ..) (DZ ..) (DZ ..) (DZ ..) (DZ ..) (DZ ..) (DZ ..)
    AM W AJ T L N R K M Q
    (by have:=F q0 0;have:=F q2 0;omega) (by have:=F q0 1;have:=F q2 1;omega) (by have:=F q0 2;have:=F q2 2;omega)
    (by have:=E q0 0;have:=E G 0;omega) (by have:=E q0 1;have:=E G 1;omega) (by have:=E q0 2;have:=E G 2;omega)
    k (Nat.sub H k) (by omega) (by simp only[Vn];omega) pos neg
   change FH P=_ at AB;rw[ih (by omega) P.1 P.2,sum_range_succ];dsimp only[FH]at AB;simp only[Vn]at AB ⊢;linarith
 simpa only[Vo,Vn,Vq,VZ,VV,H] using AF (H+1) le_rfl 0 0
lemma RH(q:DG):Mw q=Hn q:=by
 let A:=C6 q.1.1;let D:=C6 q.2.1.1;let C:=C6 q.2.2.1.1;let B:=4-A
 let E (acc:ℕ×ℕ) (s:ℕ):ℕ×ℕ :=
  let P:ℤ:=(s:ℤ)+A-C;let t:=B-s;let N:ℤ:=(t:ℤ)+A-D
  if 0<=P/\P<=4/\0<=N/\N<=4 then
    let M:=P.toNat;let K:=N.toNat
    (max acc.1 (max 2 (max (s+1) (max (M+1) (max (t+1) (K+1))))),max acc.2 (s/2+M/2+t/2+K/2))
  else acc
 have T a b:Fn a b=max a b:=by
  unfold Fn;cases O:a.ble b
  · have:¬a<=b:=λ h=>by rw[Nat.ble_eq.mpr h]at O;exact Bool.noConfusion O
    rw[max_eq_left (by omega)]
  · rw[max_eq_right (Nat.ble_eq.mp O)]
 have J:∀(L:List ℕ) (a:ℕ×ℕ) (s:ℕ),L.foldl E (E a s)=E (L.foldl E a) s:=by
  intro L;induction L with
  | nil=>intro _ _;rfl
  | cons u us ihL =>
    intro a s;simp only[Ux,<-ihL];congr 1;dsimp only[E];split_ifs<;>(ext<;>dsimp only<;>ac_rfl)
 have Q:∀k H G,Mw.go A D C B k H G=(List.range k).foldl E (H,G):=by
  intro k;induction k with
  | zero=>intro H G;rfl
  | succ k ih =>
    intro H G;rw[Ww,W5,Ux,List.foldl_nil];dsimp only[Mw.go]
    have F:(Nat.ble C (Nat.add k A)&&Nat.ble (Nat.add k A) (Nat.add C 4) &&
       Nat.ble D (Nat.add (Nat.sub B k) A)&&Nat.ble (Nat.add (Nat.sub B k) A) (Nat.add D 4))=true ↔
       (0<=(k:ℤ)+A-C/\(k:ℤ)+A-C<=4/\0<=((B-k:ℕ):ℤ)+A-D/\((B-k:ℕ):ℤ)+A-D<=4):=by
      simp only[Vb,Wp,Vo,Vn];omega
    by_cases I:(0<=(k:ℤ)+A-C/\(k:ℤ)+A-C<=4/\0<=((B-k:ℕ):ℤ)+A-D/\((B-k:ℕ):ℤ)+A-D<=4)
    · rw[VK (F.mpr I),ih];have S:k+A-C=((k:ℤ)+A-C).toNat:=by omega
      have R:B-k+A-D=(((B-k:ℕ):ℤ)+A-D).toNat:=by omega
      have U (a b:ℕ):Nat.div a b=a/b:=rfl
      have V:(Fn H (Fn 2 (Fn (Nat.add k 1) (Fn (Nat.add (Nat.sub (Nat.add k A) C) 1) (Fn (Nat.add (Nat.sub B k) 1) (Nat.add (Nat.sub (Nat.add (Nat.sub B k) A) D) 1))))),
        Fn G (Nat.add (Nat.add (Nat.div k 2) (Nat.div (Nat.sub (Nat.add k A) C) 2)) (Nat.add (Nat.div (Nat.sub B k) 2) (Nat.div (Nat.sub (Nat.add (Nat.sub B k) A) D) 2))))=E (H,G) k:=by
       dsimp only[E];rw[VK I];simp only[T,Vo,Vn,U,S,R];ext;rfl;dsimp only;congr 1;ring
      rw[V,J]
    · rw[VJ (λ h=>I (F.mp h)),ih];dsimp only[E];rw[VJ I]
 exact Q (B+1) 2 0
lemma Pa(A B C D:Q5) (K:∀s∈A,1<=s.length) (J:∀s∈B,1<=s.length) (N:∀s∈C,1<=s.length) (M:∀s∈D,1<=s.length) (F:Fw (ES A)) (G:Fw (ES B)) (H:Fw (ES C)) (I:Fw (ES D)) (sMC:ℕ) (E:List DG) (p n:ℕ): FH (E8 (Dp (BU (ES A))) (Dp (CQ (ES B))) (Dp (BU (ES C))) (Dp (CQ (ES D))) (E.map (E6 sMC)) p n) = ((p:ℤ)-n)+(E.map (eQ (ES A) (ES B) (ES C) (ES D) sMC)).sum:=by
 induction E generalizing p n with
 | nil=>simp[E8,FH]
 | cons q E ih =>
  simp only[Uq,E8,Uw];have L:=I6 A B C D K J N M F G H I sMC q;set r:=Gg (Dp (BU (ES A))) (Dp (CQ (ES B))) (Dp (BU (ES C))) (Dp (CQ (ES D))) (E6 sMC q);set m:=Nf (Nat.add p r.1) (Nat.add n r.2)
  have hm:(m.1:ℤ)-m.2=((p:ℤ)-n)+((r.1:ℤ)-r.2):=by dsimp only[m];rw[Mx];simp only[Vo];push_cast;ring
  change FH (E8 _ _ _ _ (E.map (E6 sMC)) m.1 m.2)=_;rw[ih m.1 m.2,hm];dsimp only[FH]at L;linarith
lemma Ml(A B C D:Q5) (L:∀s∈A,1<=s.length) (K:∀s∈B,1<=s.length) (N:∀s∈C,1<=s.length) (M:∀s∈D,1<=s.length) (G:Fw (ES A)) (H:Fw (ES B)) (I:Fw (ES C)) (J:Fw (ES D)) (sMC:ℕ) (E:List (DG×ℕ)) (p n:ℕ): FH (GM (Dp (BU (ES A))) (Dp (CQ (ES B))) (Dp (BU (ES C))) (Dp (CQ (ES D))) (E.map λ x=>(E6 sMC x.1,x.2)) p n) = ((p:ℤ)-n)+(E.map λ x=>(x.2:ℤ)*eQ (ES A) (ES B) (ES C) (ES D) sMC x.1).sum:=by
 induction E generalizing p n with
 | nil=>simp[GM,FH]
 | cons x xs ih =>
  rcases x with⟨q,w⟩;simp only[Uq,GM,Uw];have F:=I6 A B C D L K N M G H I J sMC q;set r:=Gg (Dp (BU (ES A))) (Dp (CQ (ES B))) (Dp (BU (ES C))) (Dp (CQ (ES D))) (E6 sMC q);set m:=Nf (Nat.add p (Nat.mul w r.1)) (Nat.add n (Nat.mul w r.2))
  have hm:(m.1:ℤ)-m.2=((p:ℤ)-n)+(w:ℤ)*((r.1:ℤ)-r.2):=by dsimp only[m];rw[Mx];simp only[Vo,Vp];push_cast;ring
  change FH (GM _ _ _ _ (xs.map λ x=>(E6 sMC x.1,x.2)) m.1 m.2)=_;rw[ih m.1 m.2,hm];dsimp only[FH]at F;rw[F]at *;linarith
lemma G9(A:List (Bool×Bool)) (D:1<=A.length) (F:A.length<=9) (l r:Fin 26) (a b c:ℕ) (E:a+b+c<=4): (B3 (JO l A) (Bx r.1) (Bw r.1)).get a b c<=20854:=by have C:=E0 l.1 l.isLt;have B:=E0 r.1 r.isLt;exact (Ke 2 ⟨_,C.2.1⟩ ⟨_,C.2.2.1⟩ ⟨_,B.2.1⟩ ⟨_,B.2.2.1⟩ A D a b c 4 (VM 4) E).trans (N6 ▸ sum_le_sum λ j _=>Nat.choose_le_choose j (by omega))
lemma I7{m:ℕ} (hm:1<=m) {q:DG} (K:q∈ET 0): eP m (Eo q)=eP m q/\eP m (Ej q)=eP m q/\eP m (Ed q)=eP m q:=by
 classical
 let z:Fin m->Bool:=λ _=>false;let B:Fin m->Fin m->Bool:=λ _ _=>false;let V:=DQ m hm;let P (r:DG) (g:Fin (6+m)->Fin (6+m)->Bool):=CB g=B/\B2 (DM g)=r.1/\B2 (DX g)=r.2.1/\B2 (DV g)=r.2.2.1/\B2 (Dg g)=r.2.2.2/\V g z z z z;have R:(λ l:Fin 26=>C4 2 (Bx l.1) (Bw l.1) (List.ofFn λ _:Fin m=>(false,false)))=B9 m:=funext λ l=>by rw[show List.ofFn (λ _:Fin m=>(false,false))=List.replicate m (false,false) by ext i x;simp,Ef m hm l]
 have C:By B=0:=by simp[By,B]
 have F r (hr:r∈ET 0):eP m r=((univ.filter (P r)).card:ℤ):=by
  simp only[ET,SX,Vw]at hr;rcases hr with⟨M,N,X,O,I,H⟩;have h:=(Fz hm B z z z z r.1 r.2.1 r.2.2.1 r.2.2.2 ⟨M,N,X,O⟩ I (by rw[C];unfold Ei at H;omega)).symm
  dsimp only[z,B]at h;rw[C,R]at h;exact h
 have E {r} (h:r∈Dk q):=F r (KJ K h);have s:=Dq q;rw[F _ K,E (FZ s),E (Fa s),E (FO s)];have J {n} {x y:Fin n} (h:x.1=y.1:=by dsimp;omega):=Uf h
 have D (f:(Fin (6+m)->Fin (6+m)->Bool)->(Fin (6+m)->Fin (6+m)->Bool)) (Q:DG->DG) (hi:∀g,f (f g)=g) (hQ:Q (Q q)=q)
  (hcr:∀g,(B2 (DM (f g)),B2 (DX (f g)),B2 (DV (f g)),B2 (Dg (f g)))=Q (B2 (DM g),B2 (DX g),B2 (DV g),B2 (Dg g)))
  (hmc:∀g,CB g=B->CB (f g)=B) (hv:∀g,V (f g) z z z z↔V g z z z z):((univ.filter (P (Q q))).card:ℤ)=((univ.filter (P q)).card:ℤ):=by
  have G r g (A:P r g):P (Q r) (f g):=by rcases A with⟨m0,W,U,S,T,L⟩;have e:=hcr g;rw[W,U,S,T]at e;exact⟨hmc g m0,congrArg Prod.fst e,congrArg (λ x=>x.2.1) e,congrArg (λ x=>x.2.2.1) e,congrArg (λ x=>x.2.2.2) e,(hv g).mpr L⟩
  exact_mod_cast Wk (λ g _=>f g) (λ g A=>by rw[SX]at A ⊢;simpa only[hQ] using G (Q q) g A) (λ x _ y _ h=>by rw[<-hi x,<-hi y,h]) (λ g A=>⟨f g,by rw[SX]at A ⊢;exact G q g A,hi g⟩)
 exact⟨D DN Eo Gm (KG q) M7 (λ g h=>by funext i j;have t:=Vl (Vl h i) ⟨m-1-j.1,by omega⟩;simp only[CB,DN]at t ⊢;convert t using 2;exact J) (Fb hm · z z z z),
  D De Ej Ip (KH q) M8 (λ g h=>by funext i j;have t:=Vl (Vl h ⟨m-1-i.1,by omega⟩) j;simp only[CB,De]at t ⊢;convert t using 2;exact J) (F9 hm · z z z z),
  D EO Ed GX (Jo q) MF (λ g h=>by funext i j;exact Vl (Vl h j) i) (Ft hm · z z z z)⟩
def JP:List ((ℕ×ℕ)×QuadArgs×ℕ):=FI.map λ x=>(Mw x.1,(E6 0 x.1,x.2))
def I8(t:ℕ×ℕ):List (QuadArgs×ℕ):=(JP.filter λ x=>x.1==t).map Prod.snd
def Kx:Bool :=
 let B:=JP.all λ x=>let t:=x.1;t==(2,0)||t==(3,1)||t==(3,2)||t==(4,1)||t==(4,2)||t==(5,2)||t==(5,3)||t==(5,4);let A p q L v:=JE (GM (Dp p) (Dp q) (Dp p) (Dp q) L 0 0) v
 B&&A H3 H4 (JP.map Prod.snd) 3828&&A G0 G3 (I8 (2,0)) 1644
def NM:Bool :=
 let C:=I8 (3,1);let A:=I8 (3,2);let B p q:=let D:=Dp p;let H:=Dp q;λ L v=>JE (GM D H D H L 0 0) v;let G:=B G0 G3;let E:=B GO HV;let F:=B Gf HW;let I:=B G2 HX
 G C 3684&&E C 5904&&F C 8124 &&
 G A 2516&&E A 6936&&F A 13620&&I A 22568
def NO:Bool :=
 let K:=I8 (4,1);let E:=I8 (4,2);let D:=I8 (5,2);let C:=I8 (5,3);let B:=I8 (5,4);let A p q:=let N:=Dp p;let P:=Dp q;λ L v=>JE (GM N P N P L 0 0) v;let I:=A G0 G3;let G:=A GO HV;let H:=A Gf HW;let F:=A G2 HX;let J:=A JK Ia;let M:=A J8 LB;let O:=A Mv Oa;let Q:=A Q2 Q3
 I K 252&&G K 396&&H K 540&&F K 684 &&
 I E 492&&G E 1124&&H E 1996&&F E 3108&&J E 4460 &&
 I D 520&&G D 1716&&H D 3536&&F D 5980&&J D 9048&&M D 12740 &&
 I C 1372&&G C 6820&&H C 19332&&F C 41884&&J C 77452&&M C 129012&&O C 199540 &&
 I B 175&&G B 1448&&H B 5961&&F B 17074&&J B 39383&&M B 78720&&O B 142153&&Q B 237986
lemma Ka:Kx=true:=by decide +kernel
lemma Nh:NM=true:=by decide +kernel
lemma Ni:NO=true:=by decide +kernel
lemma I9{q:DG} (o:q∈ET 0) {m0 J:ℕ} (M:Hn q=(m0,J)) (t:2<=m0): ∀m,m0<=m->DP (J+1) (λ n=>eP n q) m=0:=by
 let A:=C6 q.1.1;let F:=B9;let u (s:ℕ):ℤ:=(s:ℤ)+(A:ℤ)-(C6 q.2.2.1.1:ℤ);let v (s:ℕ):=(4-A)-s;let w (s:ℕ):ℤ:=(v s:ℤ)+(A:ℤ)-(C6 q.2.1.1:ℤ);let R s:=0<=u s/\u s<=4/\0<=w s/\w s<=4;let G s:=max 2 (max (s+1) (max ((u s).toNat+1) (max (v s+1) ((w s).toNat+1))));let H s:=s/2+(u s).toNat/2+v s/2+(w s).toNat/2;let B (acc:ℕ×ℕ) s:=if R s then (max acc.1 (G s),max acc.2 (H s)) else acc
 have W (L:List ℕ) (init:ℕ×ℕ):let r:=L.foldl B init;init.1<=r.1/\init.2<=r.2/\(init.1<=5->(∀s∈L,s<=4)->r.1<=5)/\(∀s∈L,R s->G s<=r.1/\H s<=r.2):=by
  induction L generalizing init with
  | nil=>exact⟨VM _,VM _,λ h _=>h,λ _ h=>by simp at h⟩
  | cons s0 ss ih =>
   simp only[Ux];have E:=ih (B init s0);have S:init.1<=(B init s0).1/\init.2<=(B init s0).2:=by dsimp[B];split_ifs;exact⟨le_max_left _ _,le_max_left _ _⟩;exact⟨VM _,VM _⟩
   refine⟨S.1.trans E.1,S.2.trans E.2.1,λ K V=>E.2.2.1 (by dsimp[B,G];split_ifs with h;have:=V s0 Uu;dsimp[R,v]at h ⊢;omega;exact K) λ x Z=>V x (Ut _ Z),λ s O Q=>?_⟩
   rcases List.mem_cons.mp O with rfl | hm
   · have T:G s<=(B init s).1/\H s<=(B init s).2:=by dsimp[B];rw[VK Q];exact⟨le_max_right _ _,le_max_right _ _⟩
     exact⟨T.1.trans E.1,T.2.trans E.2.1⟩
   · exact E.2.2.2 s hm Q
 have P:=W (List.range (4-A+1)) (2,0);have j:m0<=5:=by have K:=P.2.2.1 (by omega) λ s O=>(by simp only[Wy]at O;omega);change (Hn q).1<=5 at K;rw[M]at K;exact K
 have C (l r:Fin 26) a b c (hd:a+b+c<=m0-1) m (hm:m0<=m):DP ((a+b+c)/2+1) (λ n=>((B3 (F n l) (Bx r.1) (Bw r.1)).get a b c:ℤ)) m=0:=by
  simp_rw[Lm,Vs,Wq,Vq];rw[Gy];refine WK λ i _=>?_;split_ifs
  · have g d (h:DP d (λ n=>(((F n l).get i.1).get a b c:ℤ)) m=0) (e:(a+b+c)/2+1=d:=by omega):=e.symm ▸ h
    rcases (by omega:a+b+c<=1\/a+b+c=2\/a+b+c=3\/a+b+c=4) with h | h | h | h
    · exact g 1 (Fv m (by omega) l i.1 i.isLt a b c h)
    · exact g 2 (GR m (by omega) l i.1 i.isLt a b c (by omega))
    · exact g 2 (JM m (by omega) l i.1 i.isLt a b c (by omega))
    · exact g 3 (Oc m (by omega) l i.1 i.isLt a b c (by omega))
  · exact FN _ m
 let p:=m0-1;let I:=(· / 2);refine JC (m0:=m0) (D:=J) (pTC:=p) (pBC:=p) (pML:=p) (pMR:=p) F F F F I I I I 0 q.1.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1 C C C C ?_;intro s O X Y f y _ _
 have:=GC q.1.1;have:=GC q.2.2.1.1;have:=GD q.1.1;have:=GD q.2.1.1
 have N:G s<=(Hn q).1/\H s<=(Hn q).2:=P.2.2.2 s (List.mem_range.mpr (by omega)) ⟨by dsimp[u,A];omega,by dsimp[u,A];omega,by dsimp[w,v,A];omega,by dsimp[w,v,A];omega⟩
 rw[M]at N;dsimp only[G,H]at N;have U (x:ℤ) (k:ℕ) (h:x=k):x.toNat=k:=h ▸ Int.toNat_natCast k;rw[U _ X (by dsimp[u,A];omega),U _ Y (by dsimp[w,v,A];omega)]at N;simp only[Nat.sub_zero,v,A,p,I]at N ⊢;omega
open Classical in
lemma LZ(m:ℕ) (hm:2<=m): 2*((univ.filter λ g:Fin (6+m)->Fin (6+m)->Bool => DR m m g/\By (CB g)=0).card:ℤ) = 103*(m:ℤ)^4+670*(m:ℤ)^3+1737*(m:ℤ)^2+2556*(m:ℤ)+2242:=by
 let G:=Fin (6+m)->Fin (6+m)->Bool;let z:Fin m->Bool:=λ _=>false;let D:Fin m->Fin m->Bool:=λ _ _=>false;let F:=B9
 have AG:(univ.filter λ g:G=>DR m m g/\By (CB g)=0)=univ.filter λ g:G=>CB g=D/\DQ m (by omega) g z z z z:=by
  ext g;simp only[SX];have hz:By (CB g)=0↔CB g=D:=⟨λ h=>by funext i j;have:(CB g i j).toNat<=By (CB g):=(Wb (f:=λ j=>(CB g i j).toNat) (λ _ _=>Wi _) (V5 j)).trans (Wb (f:=λ i=>∑j,(CB g i j).toNat) (λ _ _=>Wi _) (V5 i));cases hc:CB g i j<;>simp_all [D],λ h=>by rw[h];simp[By,D]⟩
  rw[hz];refine⟨λ⟨⟨hbs,C⟩,hmc⟩=>⟨hmc,hbs,by simp[z],by simp[z],by simp[z],by simp[z],λ p _=>C p⟩,λ⟨hmc,hbs,_,_,_,_,C⟩=>⟨⟨hbs,λ p=>?_⟩,hmc⟩⟩
  by_cases B:3<=p.1.1/\p.1.1<3+m/\3<=p.2.1/\p.2.1<3+m
  · have gf {a b:Fin (6+m)} (ha:3<=a.1/\a.1<3+m) (hb:3<=b.1/\b.1<3+m):g a b=false:=by have:=Vl (Vl hmc ⟨a.1-3,by omega⟩) ⟨b.1-3,by omega⟩;simpa[CB,D,show 3+(a.1-3)=a.1 by omega,show 3+(b.1-3)=b.1 by omega] using this
    let nj:Fin (6+m):=⟨if p.2.1+1<3+m then p.2.1+1 else p.2.1-1,by split_ifs<;>omega⟩
    exact⟨(p.1,nj),Or.inl ⟨rfl,by dsimp[nj];split_ifs<;>omega⟩,(gf ⟨B.1,B.2.1⟩ (by dsimp[nj];split_ifs<;>omega)).trans (gf ⟨B.1,B.2.1⟩ ⟨B.2.2.1,B.2.2.2⟩).symm⟩
  · exact C p B
 let S (L:List (DG×ℕ)) n:ℤ:=(L.map λ x=>(x.2:ℤ)*eP n x.1).sum
 have Y:((univ.filter λ g:G=>CB g=D/\DQ m (by omega) g z z z z).card:ℤ)=S FI m:=by
  have h1:=EV (by omega:1<=m) D z z z z
  have hF:(λ l:Fin 26=>C4 2 (Bx l.1) (Bw l.1) (List.ofFn λ _:Fin m=>(false,false)))=F m:=funext λ l=>by dsimp only[F];rw[show List.ofFn (λ _:Fin m=>(false,false))=List.replicate m (false,false) by ext i x;simp,Ef m (by omega) l]
  dsimp only[z,D]at h1;rw[show By D=0 by simp[By,D],hF]at h1;rw[h1]
  have d (q:DG) (E:q∈ET 0):=I7 (by omega:1<=m) E
  dsimp only[S,F];rw[V3 (show _=ET 0 by ext q;simp[ET]) λ _ _=>rfl]
  exact IZ (λ q=>eP m q) (λ _ E _ A=>KJ E A) (λ q E=>(d q E).1) (λ q E=>(d q E).2.1) (λ q E=>(d q E).2.2)
 rw[AG,Y];let b t:=FI.filter λ x=>Hn x.1==t;have AC:=Ka;simp only[Kx,Vb]at AC;rcases AC with⟨⟨o,_⟩,a0⟩;have AD:=Nh;simp only[NM,Vb]at AD;rcases AD with⟨⟨⟨⟨⟨⟨a1,a2⟩,a3⟩,b0⟩,b1⟩,b2⟩,b3⟩;have AA:=Ni;simp only[NO,Vb]at AA;rcases AA with⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0,c1⟩,c2⟩,c3⟩,d0⟩,d1⟩,d2⟩,d3⟩,d4⟩,e0⟩,e1⟩,e2⟩,e3⟩,e4⟩,e5⟩,f0⟩,f1⟩,f2⟩,f3⟩,f4⟩,f5⟩,f6⟩,g0⟩,g1⟩,g2⟩,g3⟩,g4⟩,g5⟩,g6⟩,g7⟩;rcases El with⟨_,H,N,O,V,Z,p7,p8,p9⟩;rcases GP with⟨_,q2,I,M,U,X,q7,q8,q9⟩;have AF t x (A:x∈b t):x.1∈ET 0:=Jy (Ur A)
 have W:JP=FI.map λ x=>(Hn x.1,(E6 0 x.1,x.2)):=by unfold JP;exact Uv λ x _=>by rw[RH]
 rw[W]at o
 have AN (t:ℕ×ℕ):I8 t=(b t).map λ x=>(E6 0 x.1,x.2):=by rw[I8,W];dsimp only[b];induction FI with | nil=>rfl | cons x xs ih=>simp only[Uq,W1];cases Hn x.1==t<;>simp[ih]
 have e {t n pN qN v} {c w:ℤ} (ep:BU (F n)=pN) (eq:CQ (F n)=qN)
  (hbe:JE (GM (Dp pN) (Dp qN) (Dp pN) (Dp qN) (I8 t) 0 0) v=true)
  (C:1<=n/\n<=9:=by omega) (ht:c*(v:ℤ)=w:=by norm_num):c*S (b t) n=w:=by
  rw[AN]at hbe;let R:=List.replicate n (false,false);have k:∀s∈([R]:Q5),1<=s.length:=by simp[R];omega
  have AB:ES [R]=F n:=funext λ l=>by simp[ES,CJ,Fc,R,F,Ef n C.1 l]
  have Q:Fw (ES [R]):=λ l r a b c hs=>by rw[AB];dsimp only[F];rw[Ef n C.1 l];have:=G9 R (by simp[R];omega) (by simp[R];omega) l r a b c hs;dsimp only[JO,R]at this;omega
  have T:=Ml [R] [R] [R] [R] k k k k Q Q Q Q 0 (b t) 0 0;rw[AB,ep,eq]at T;dsimp only[JE,FH]at hbe T
  have:=Nat.beq_eq.mp hbe;simp only[Vo,Vq,VZ,VV]at this T
  rw[show S (b t) n=(v:ℤ) by dsimp only[S,eP,F]at T ⊢;omega];exact ht
 have hΔ L m0 deg (hm0:2<=m0) (hL:∀x∈L,x.1∈ET 0/\Hn x.1=(m0,deg)) n (C:m0<=n):DP (deg+1) (S L) n=0:=by
  induction L with
  | nil=>simp only[S,List.map_nil,List.sum_nil];exact FN _ n
  | cons x xs ih =>
   rw[show S (x :: xs)=λ t=>(x.2:ℤ)*eP t x.1+S xs t by funext t;simp[S],K5,GB]
   have A:=hL x Uu;rw[I9 A.1 A.2 hm0 n C,VY,VV];exact ih λ y hy=>hL y (Ut _ hy)
 have AE:S FI m=S (b (2,0)) m+S (b (3,1)) m+S (b (3,2)) m+S (b (4,1)) m+S (b (4,2)) m+S (b (5,2)) m+S (b (5,3)) m+S (b (5,4)) m:=by
  have hp (L:List (DG×ℕ)) (f:DG×ℕ->ℤ) (hL:∀x∈L,Hn x.1∈([(2,0),(3,1),(3,2),(4,1),(4,2),(5,2),(5,3),(5,4)]:List (ℕ×ℕ))):
   let g t:=((L.filter λ x=>Hn x.1==t).map f).sum;(L.map f).sum=g (2,0)+g (3,1)+g (3,2)+g (4,1)+g (4,2)+g (5,2)+g (5,3)+g (5,4):=by
   induction L with
   | nil=>simp
   | cons x xs ih=>have:=ih λ y hy=>hL y (Ut _ hy);have A:=hL x Uu;simp only[U3,U4,VO]at A;rcases A with h | h | h | h | h | h | h | h<;>simp[h]<;>linarith
  dsimp only[S,b]
  exact hp FI (λ x=>(x.2:ℤ)*eP m x.1) λ x A=>by
   have hm:=List.all_eq_true.mp o _ (List.mem_map_of_mem A);simp only[Vj,VI]at hm;rcases hm with ((((((h | h) | h) | h) | h) | h) | h) | h<;>simp[h]
 have K m0 deg (c:ℤ) (P:ℤ->ℤ) (hP:∀n:ℕ,m0<=n->DP (deg+1) (λ t:ℕ=>P t) n=0)
  (hb:∀j < deg+1,c*S (b (m0,deg)) (m0+j)=P (m0+j:ℕ)) (hlo:∀n,2<=n->n < m0->c*S (b (m0,deg)) n=P n) (hm0:2<=m0:=by omega):c*S (b (m0,deg)) m=P m :=
  if h:m0<=m then GF (deg+1) m0 (λ n=>c*S (b (m0,deg)) n) (λ n=>P n) (λ n C=>by rw[GB,hΔ _ m0 deg hm0 (λ x A=>⟨AF _ x A,beq_iff_eq.mp (List.mem_filter.mp A).2⟩) n C,VY]) hP hb m h else hlo m hm (by omega)
 have K1 m0 u v (hb:∀j<2,1*S (b (m0,1)) (m0+j)=u*(m0+j:ℕ)+v) (hlo:∀n,2<=n->n < m0->1*S (b (m0,1)) n=u*n+v) (hm0:2<=m0:=by omega):=K m0 1 1 (λ n=>u*n+v) (λ n _=>RR u v n) hb hlo hm0
 have K2 m0 u v w (hb:∀j<3,1*S (b (m0,2)) (m0+j)=u*(m0+j:ℕ)^2+v*(m0+j:ℕ)+w) (hlo:∀n,2<=n->n < m0->1*S (b (m0,2)) n=u*n^2+v*n+w) (hm0:2<=m0:=by omega):=K m0 2 1 (λ n=>u*n^2+v*n+w) (λ n _=>Ki u v w n) hb hlo hm0
 have:=K 2 0 1 (λ _=>1644) (λ n _=>RT 1644 n) (λ j J=>by interval_cases j;exact e H q2 a0) (λ n _ _=>by omega)
 have:=K1 3 2220 (-756) (λ j J=>by interval_cases j;exact e N I a2;exact e O M a3) (λ n _ _=>by interval_cases n;exact e H q2 a1)
 have:=K2 3 1132 (-1240) 468 (λ j J=>by interval_cases j;exact e N I b1;exact e O M b2;exact e V U b3) (λ n _ _=>by interval_cases n;exact e H q2 b0)
 have:=K1 4 144 (-36) (λ j J=>by interval_cases j;exact e O M c2;exact e V U c3) (λ n _ _=>by interval_cases n;exact e H q2 c0;exact e N I c1)
 have:=K2 4 120 32 (-52) (λ j J=>by interval_cases j;exact e O M d2;exact e V U d3;exact e Z X d4) (λ n _ _=>by interval_cases n;exact e H q2 d0;exact e N I d1)
 have:=K2 5 312 (-364) 0 (λ j J=>by interval_cases j;exact e V U e3;exact e Z X e4;exact e p7 q7 e5) (λ n _ _=>by interval_cases n;exact e H q2 e0;exact e N I e1;exact e O M e2)
 have:=K 5 3 1 (λ n=>496*n^3+(-932)*n^2+684*n+(-236)) (λ n _=>L5 496 (-932) 684 (-236) n) (λ j J=>by interval_cases j;exact e V U f3;exact e Z X f4;exact e p7 q7 f5;exact e p8 q8 f6) (λ n _ _=>by interval_cases n;exact e H q2 f0;exact e N I f1;exact e O M f2)
 have:=K 5 4 2 (λ n=>103*n^4+(-322)*n^3+473*n^2+(-396)*n+178) (λ n _=>SB 103 (-322) 473 (-396) 178 n) (λ j J=>by interval_cases j;exact e V U g3;exact e Z X g4;exact e p7 q7 g5;exact e p8 q8 g6;exact e p9 q9 g7) (λ n _ _=>by interval_cases n;exact e H q2 g0;exact e N I g1;exact e O M g2)
 rw[AE];linarith
end
end OMA.A146123Proof
open Finset OMA.S_oeis_a146123
namespace OMA.A146123Proof
section
open Finset
lemma Lo{α:Type*} [Fintype α] {p:α->Prop} [DecidablePred p] {x:α}:x∈univ.filter p↔p x:=by simp
abbrev Q7:=Fin 26->Xj Tet
abbrev Sd:=List (List (Bool×Bool))
abbrev IP(l:Fin 26) s:=C4 2 (Bx l.1) (Bw l.1) s
abbrev Se(A B C D:Q7) s (q:DG):=DB A B C D s q.1.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1
abbrev QZ(s m0:ℕ) (F:ℕ->Q7) (d:ℕ->ℕ):Prop :=
 ∀l:Fin 26,∀i<26,∀a b c,a+b+c<=4-s->∀m,m0<=m->DP (d (a+b+c)+1) (λ n=>(((F n l).get i).get a b c:ℤ)) m=0
abbrev Nj(F:Q7) (L:Sd):Prop:=∀l:Fin 26,F l=CJ (L.map (IP l))
abbrev La(L:Sd):Prop:=∀s∈L,1<=s.length/\s.length<=9
lemma Qa{sMC:ℕ} {q:DG} (A:q∈ET sMC): C6 q.1.1+C6 q.2.2.2.1=C6 q.2.1.1+C6 q.2.2.1.1:=by
 simp only[ET,Lo]at A;have B m:C6 m = ∑r:Fin 3,∑c:Fin 3,(C1 m r c).toNat:=by simp[C6,Uk,Dh m];ring
 simp_rw[B,<-V6];exact V3 rfl λ r _=>V3 rfl λ c _=>A.2.2.2.2.1 r c
lemma Gc{sMC m0 D:ℕ} (A B C E:ℕ->Q7) (d1 d2 L J:ℕ->ℕ) (M:QZ sMC m0 A d1) (O:QZ sMC m0 B d2) (N:QZ sMC m0 C L) (P:QZ sMC m0 E J) (Q:∀s H t I,s+t<=4-sMC->H+I<=4-sMC->d1 s+d2 H+L t+J I<=D): ∀m,m0<=m->DP (D+1) (λ n=>∑q∈ET sMC,Se (A n) (B n) (C n) (E n) sMC q) m=0:=by
 have G {F d} (hF:QZ sMC m0 F d) (l r:Fin 26) a b c (hc:a+b+c<=4-sMC) m (hm:m0<=m):DP (d (a+b+c)+1) (λ n=>((B3 (F n l) (Bx r.1) (Bw r.1)).get a b c:ℤ)) m=0:=by simp_rw[Lm,Vs,Wq,Vq];rw[Gy];exact WK λ i _=>by split_ifs;exact hF l i.1 i.isLt a b c hc m hm;exact FN _ m
 intro m hm;rw[Gy];refine WK λ q K=>?_
 have:=Qa K;have:C6 q.1.1+sMC<=4:=by simp only[ET,Lo]at K;have:=K.2.2.2.2.2;unfold Ei at this;omega
 let p:=4-sMC;refine JC (m0:=m0) (D:=D) (pTC:=p) (pBC:=p) (pML:=p) (pMR:=p) A B C E d1 d2 L J sMC q.1.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1 (G M) (G O) (G N) (G P) ?_ m hm;intro s T H I R S _ _
 have:=GC q.1.1;have:=GC q.2.2.1.1;have:=GD q.1.1;have:=GD q.2.1.1
 exact⟨by omega,by omega,by omega,by omega,Q s H (4-C6 q.1.1-sMC-s) I (by omega) (by omega)⟩
lemma GZ(s:ℕ) (A B C D:Q7) (J H G I:Sd) (O:La J) (S:La H) (Q:La G) (N:La I) (Y:J.length<=6) (X:H.length<=6) (Z:G.length<=6) (V:I.length<=6) (f1:Nj A J) (f2:Nj B H) (R:Nj C G) (P:Nj D I): FH (E8 (Dp (BU A)) (Dp (CQ B)) (Dp (BU C)) (Dp (CQ D)) ((Jp s).map (E6 s)) 0 0) = ∑q∈ET s,Se A B C D s q:=by
 have E {F L} (h:La L) (hl:L.length<=6) (hF:Nj F L) (l r:Fin 26) a b c (hs:a+b+c<=4):(B3 (F l) (Bx r.1) (Bw r.1)).get a b c<2^18:=by
  rw[hF l];have t:=J3 (L.map (IP l)) 20854 (λ _ W d x y z U=>by rcases List.mem_map.mp W with⟨u,M,rfl⟩;exact G9 u (h u M).1 (h u M).2 l d x y z U) r a b c hs
  rw[U1]at t;omega
 have K {F L} (h:Nj F L):(λ l=>CJ (L.map (IP l)))=F:=funext λ l=>(h l).symm;let g {L} (h:La L) x hx:=(h x hx).1;obtain rfl:A=(λ l=>CJ (J.map (IP l))):=(K f1).symm;obtain rfl:B=(λ l=>CJ (H.map (IP l))):=(K f2).symm;obtain rfl:C=(λ l=>CJ (G.map (IP l))):=(K R).symm;obtain rfl:D=(λ l=>CJ (I.map (IP l))):=(K P).symm
 have T:=Pa J H G I (g O) (g S) (g Q) (g N)
   (E O Y f1) (E S X f2) (E Q Z R) (E N V P) s (Jp s) 0 0
 exact T.trans (by rw[Vq,VZ,VV,<-LA,XS _ (RD s)])
def JA:List QuadArgs:=(Jp 1).map (E6 1)
def Ky:Bool :=
 let G:=JA;let c:=Dp;let D a b d e v:=JE (E8 a b d e G 0 0) v;let B a b d v:=D a b d b v;let F:=c Jb;let C:=c KN;let A:=c KO;let E:=c KP
 (B A C F 86&&D A E F C 16&&B A C A 5&&D A E A C 0&&B A E A 0) &&
 B (c Iu) (c G3) (c Iu) 7&&B (c HT) (c HV) (c HT) 9 &&
 B (c G4) (c HW) (c G4) 11&&B (c IF) (c HX) (c IF) 13 &&
 B (c Iv) (c Ia) (c Iv) 15
def NP:Bool :=
 let F:=JA;let c:=Dp;let A a b d v:=JE (E8 a b d b F 0 0) v;let C:=c HV;let D:=c HW;let B:=c HX;let E:=c Ia
 A (c Iu) (c G3) (c KL) 124&&A (c HT) C (c IE) 184 &&
 A (c G4) D (c Ho) 256&&A (c IF) B (c It) 340&&A (c Iv) E (c KM) 436 &&
 A (c KT) C (c GO) 194&&A (c Hp) D (c Gf) 536 &&
 A (c Hq) B (c G2) 1062&&A (c KU) E (c JK) 1808&&A (c LS) (c LB) (c J8) 2810
lemma Kb:Ky=true:=by decide +kernel
lemma Nk:NP=true:=by decide +kernel
open Classical in
lemma FL{m:ℕ} (hm:1<=m) (M:Fin m->Fin m->Bool) (a b c d:Fin m->Bool):
 let A (M:Fin m->Fin m->Bool) (a b c d:Fin m->Bool):=
   (univ.filter λ g:Fin (6+m)->Fin (6+m)->Bool=>CB g=M/\DQ m hm g a b c d).card
 A (λ i j=>M i ⟨m-1-j.1,by omega⟩) (λ j=>a ⟨m-1-j.1,by omega⟩) (λ j=>b ⟨m-1-j.1,by omega⟩) d c=A M a b c d /\
 A (λ i j=>M ⟨m-1-i.1,by omega⟩ j) b a (λ i=>c ⟨m-1-i.1,by omega⟩) (λ i=>d ⟨m-1-i.1,by omega⟩)=A M a b c d /\
 A (λ i j=>M j i) c d a b=A M a b c d:=by
 dsimp only;let V:=DQ m hm;let V0 g:=V g a b c d;have B {n} {x y:Fin n} (h:x.1=y.1:=by dsimp;omega):=Uf h
 have C (f:(Fin (6+m)->Fin (6+m)->Bool)->(Fin (6+m)->Fin (6+m)->Bool)) (TM:(Fin m->Fin m->Bool)->Fin m->Fin m->Bool) (a' b' c' d':Fin m->Bool) (hi:∀g,f (f g)=g) (hr:∀g,CB (f g)=TM (CB g)) (htm:TM (TM M)=M)
  (hv:∀g,V (f g) a' b' c' d'↔V0 g):(univ.filter λ g=>CB g=TM M/\V g a' b' c' d').card=(univ.filter λ g=>CB g=M/\V0 g).card :=
  Wk (λ g _=>f g) (λ g h=>by rw[Lo]at h ⊢;exact⟨by rw[hr,h.1,htm],(hv (f g)).mp (by rw[hi];exact h.2)⟩) (λ x _ y _ h=>by rw[<-hi x,<-hi y,h]) (λ g h=>⟨f g,by rw[Lo]at h ⊢;exact⟨by rw[hr,h.1],(hv g).mpr h.2⟩,hi g⟩)
 exact⟨C DN (λ X i j=>X i ⟨m-1-j.1,by omega⟩) _ _ _ _ Gm (λ g=>by funext i j;simp only[CB,DN];exact congrArg (g _) B) (by funext i j;exact congrArg (M i) B) (Fb hm · a b c d),
  C De (λ X i j=>X ⟨m-1-i.1,by omega⟩ j) _ _ _ _ Ip (λ g=>by funext i j;simp only[CB,De];exact Vl (congrArg g B) _) (by funext i j;exact Vl (congrArg M B) _) (F9 hm · a b c d),
  C EO (λ X i j=>X j i) _ _ _ _ GX (λ _=>rfl) rfl (Ft hm · a b c d)⟩
open Classical in
lemma Sl:a 7=4120:=by
 let G:=Fin (6+1)->Fin (6+1)->Bool;let H (p:G->Prop) [DecidablePred p]:=univ.filter p;let T:=true;let F:=false;let k (x:Bool):Fin 1->Bool:=λ _=>x;let E (x:Bool):Fin 1->Fin 1->Bool:=λ _ _=>x;let O:=VM 1;let R g:=DR 1 1 g;let V:=DQ 1 O;let V0 g:=V g (k F) (k F) (k F) (k F);have hV g (h:R g):V0 g:=by refine⟨h.1,?_,?_,?_,?_,λ p _=>h.2 p⟩<;>simp[k,F]
 have AB {g:G} (L:V0 g) p (P:p≠(3,3)):∃q,Ce p q/\g q.1 q.2=g p.1 p.2:=L.2.2.2.2.2 p (by rcases p with⟨_,_⟩;intro h;apply P;ext<;>dsimp at h ⊢<;>omega)
 have Z {g:G} {x} (h:CB g=E x):g 3 3=x:=Vl (Vl h 0) 0
 have AU:a 7=(H λ g=>R g/\CB g=E F).card+(H λ g=>R g/\CB g=E T).card:=by
  rw[show (7:ℕ)=6+1 from rfl,J9 1,XT,<-WN]
  · refine congrArg Finset.card (by ext g;simp only[H,Lo,WP];exact⟨λ L=>by cases h:g 3 3<;>[left;right]<;>exact⟨L,by funext i j;rw[Subsingleton.elim i 0,Subsingleton.elim j 0];exact h⟩,λ h=>h.elim (·.1) (·.1)⟩)
  · exact Finset.disjoint_filter.mpr λ g _ I J=>by have:=(Z I.2).symm.trans (Z J.2);simp[T,F]at this
 have n (g:G):(∃q,Ce ((3:Fin (6+1)),3) q/\g q.1 q.2=g 3 3)↔(DY g 2 0=g 3 3\/D4 g 0 0=g 3 3\/Dr g 0 2=g 3 3\/Eg g 0 0=g 3 3):=by
  refine⟨λ⟨⟨qi,qj⟩,ha,he⟩=>?_,λ h=>?_⟩
  · have rg {a b:Fin (6+1)} (I:a.1=qi.1:=by dsimp;omega) (J:b.1=qj.1:=by dsimp;omega):g a b=g 3 3:=by rwa[Uf I,Uf J]
    rcases ha with⟨I,J | J⟩ | ⟨I,J | J⟩<;>replace I:=congrArg Fin.val I<;>dsimp at I J<;>[exact .inr (.inr (.inr rg));exact .inr (.inr (.inl rg));exact .inr (.inl rg);exact .inl rg]
  · rcases h with h | h | h | h;exact⟨(2,3),.inr ⟨rfl,.inr rfl⟩,h⟩;exact⟨(4,3),.inr ⟨rfl,.inl rfl⟩,h⟩;exact⟨(3,2),.inl ⟨rfl,.inr rfl⟩,h⟩;exact⟨(3,4),.inl ⟨rfl,.inl rfl⟩,h⟩
 have Ab:((H λ g=>R g/\CB g=E F).card:ℤ)=3828:=by
  have o:H (λ g=>R g/\CB g=E F)=H λ g=>CB g=E F/\V0 g:=by
   ext g;simp only[H,Lo];refine⟨λ⟨L,M⟩=>⟨M,hV g L⟩,λ⟨M,L⟩=>⟨⟨L.1,λ p=>?_⟩,M⟩⟩;by_cases P:p=(3,3)
   · subst P;have AF:=Z M;rw[n,AF];by_contra hno;push Not at hno;have t1 {b:Bool} (h:b≠false):=Vk h;have u:=t1 hno.1;have v:=t1 hno.2.1;have w:=t1 hno.2.2.1;have x:=t1 hno.2.2.2
     have U:g 1 3=F/\g 2 2=F/\g 2 4=F:=by
      have z:=L.1 1 1 (by omega) (by omega)
      have X (p:Fin (6+1)×Fin (6+1)) (P:1<=p.1.1/\p.1.1<5/\1<=p.2.1/\p.2.1<5)
        (I:p≠(2,3)) (J:p≠(4,3)) (U:p≠(3,2)) (h4:p≠(3,4)):g p.1 p.2=F:=by
       by_contra hne;have ht:g p.1 p.2=true:=Vk hne
       have AI:({(2,3),(4,3),(3,2),(3,4),p}:Finset (Fin (6+1)×Fin (6+1))) ⊆ univ.filter (λ q:Fin (6+1)×Fin (6+1)=>1<=q.1.1/\q.1.1<1+(3+1)/\1<=q.2.1/\q.2.1<1+(3+1)):=by intro q K;simp only[V7,V8]at K;simp only[Lo];rcases K with rfl | rfl | rfl | rfl | rfl<;>(dsimp;omega)
       have Y:=sum_le_sum_of_subset (f:=λ q:Fin (6+1)×Fin (6+1)=>(g q.1 q.2).toNat) AI;rw[z,WA (by simp[I.symm]),WA (by simp[J.symm]),WA (by simp[U.symm]),WA (by simp[h4.symm]),WB]at Y
       dsimp only[DY,D4,Dr,Eg]at u v w x;rw[show g 2 3=true from u,show g 4 3=true from v,show g 3 2=true from w,show g 3 4=true from x,ht]at Y;simp at Y
      exact⟨X (1,3) (by dsimp;omega) (by decide) (by decide) (by decide) (by decide),
       X (2,2) (by dsimp;omega) (by decide) (by decide) (by decide) (by decide),
       X (2,4) (by dsimp;omega) (by decide) (by decide) (by decide) (by decide)⟩
     rcases L.2.2.2.2.2 (2,3) (by simp) with⟨⟨qi,qj⟩,ha,K⟩;dsimp only at K;rw[show g 2 3=true from u]at K
     have y {a b:Fin (6+1)} (h:g a b=F) (O:qi.1=a.1:=by dsimp;omega) (e2:qj.1=b.1:=by dsimp;omega):False:=by rw[Uf O,Uf e2,h]at K;exact Bool.noConfusion K
     rcases ha with⟨I,J | J⟩ | ⟨I,J | J⟩<;>replace I:=congrArg Fin.val I<;>dsimp at I J<;>[exact y U.2.2;exact y U.2.1;exact y AF;exact y U.1]
   · exact AB L p P
  let F1:=B9 1;let s:=List.ofFn λ _:Fin 1=>(F,F);have X:(λ l=>IP l s)=F1:=funext λ l=>(Ef 1 O l).symm;have AO:(λ l=>CJ ([s].map (IP l)))=F1:=funext λ l=>by simp[CJ,Fc,show IP l s=F1 l from Vl X l]
  have d {q}:=I7 O (q:=q);rw[o]
  have AA {p q:G->Prop} [DecidablePred p] [DecidablePred q] (h:∀g,p g↔q g):((univ.filter p).card:ℤ)=((univ.filter q).card:ℤ):=
   congrArg Nat.cast (congrArg Finset.card (by ext g;simp only[Lo,h]))
  rw[show ((H λ g=>CB g=E F/\V0 g).card:ℤ)=_ from (AA λ _=>Iff.rfl).trans (EV O (E F) (k F) (k F) (k F) (k F))];rw[show By (E F)=0 by simp[By,E,F]]
  dsimp only[E,k];rw[show (λ l:Fin 26=>C4 2 (Bx l.1) (Bw l.1) (List.ofFn λ _:Fin 1=>(F,F)))=F1 from X];rw[V3 (show _=ET 0 by ext q;simp[ET]) λ _ _=>rfl,IZ (λ q=>Se F1 F1 F1 F1 0 q) (λ _ K _=>KJ K) (λ _ K=>(d K).1) (λ _ K=>(d K).2.1) (λ _ K=>(d K).2.2)]
  have Y (l r:Fin 26) a b c (h:a+b+c<=4):(B3 (F1 l) (Bx r.1) (Bw r.1)).get a b c<2^18:=by dsimp only[F1];rw[Ef 1 O l];exact XZ (G9 (List.replicate 1 (false,false)) (by simp) (by simp) l r a b c h) (by decide)
  have m:FH (GM (Dp (BU F1)) (Dp (CQ F1)) (Dp (BU F1)) (Dp (CQ F1)) (FI.map λ x=>(E6 0 x.1,x.2)) 0 0)=((0:ℤ)-0)+(FI.map λ x=>(x.2:ℤ)*Se F1 F1 F1 F1 0 x.1).sum :=
   (λ(G1:Q7) (hG:G1=λ l=>CJ ([s].map (IP l))) (z:∀l r:Fin 26,∀a b c,a+b+c<=4->(B3 (G1 l) (Bx r.1) (Bw r.1)).get a b c<2^18)=>by
     subst hG;exact Ml [s] [s] [s] [s] (by simp[s]) (by simp[s]) (by simp[s]) (by simp[s]) z z z z 0 FI 0 0) F1 AO.symm Y
  rw[show BU F1=H3 from El.1,show CQ F1=H4 from GP.1]at m;have AC {r:ℕ×ℕ} {v:ℕ} (h:JE r v=true):FH r=(v:ℤ):=by dsimp only[JE,FH]at h ⊢;have:=Nat.beq_eq.mp h;simp only[Vo]at this;omega
  have AH:=Ka;simp only[Kx,JP,Vb]at AH;have I:=AH.1.2;rw[Up]at I;dsimp only[Function.comp_def]at I;rw[AC I,VZ,VV]at m;exact m.symm
 have Aa:((H λ g=>R g/\CB g=E T).card:ℤ)=292:=by
  let S:=H λ g=>CB g=E T/\V0 g;let A (g:G):=DY g 2 0=T;let B (g:G):=D4 g 0 0=T;let C (g:G):=Dr g 0 2=T;let D (g:G):=Eg g 0 0=T;let N (a b c d:Bool):ℤ:=((H λ g=>CB g=E T/\V g (k a) (k b) (k c) (k d)).card:ℤ)
  have hN a b c d:((S.filter λ g=>(a=T->A g)/\(b=T->B g)/\(c=T->C g)/\(d=T->D g)).card:ℤ)=N a b c d:=by
   dsimp only[N];exact congrArg Nat.cast (congrArg Finset.card (by
    ext g;simp only[S,H,V4,V5,VD,V,V0,DQ,Fin.forall_fin_one,k,E,T,F,A,B,C,D];by_cases M:CB g=λ _ _=>true
    · simp only[M,VD,Va,Wf];exact⟨λ⟨⟨I,J⟩,U,h4,h5,h6⟩=>⟨I,U,h4,h5,h6,J⟩,λ⟨I,U,h4,h5,h6,J⟩=>⟨⟨I,J⟩,U,h4,h5,h6⟩⟩
    · simp only[M,VQ]))
  have AP:H (λ g=>R g/\CB g=E T)=S.filter λ g=>A g\/B g\/C g\/D g:=by
   ext g;simp only[S,H,V4,V5,VD,A,B,C,D];refine⟨λ⟨L,M⟩=>⟨⟨M,hV g L⟩,by have:=(n g).mp (L.2 (3,3));rw[Z M]at this;exact this⟩,λ⟨⟨M,L⟩,hor⟩=>⟨⟨L.1,λ p=>?_⟩,M⟩⟩
   by_cases P:p=(3,3);subst P;rwa[n,Z M];exact AB L p P
  have AR:((S.filter λ g=>A g\/B g\/C g\/D g).card:ℤ)=N T F F F+N F T F F+N F F T F+N F F F T-N T T F F-N F F T T-N T F T F-N T F F T-N F T T F-N F T F T+N T T T F+N T T F T+N T F T T+N F T T T-N T T T T:=by generalize S=S' at hN ⊢;simp only[<-hN,WH,Vs,Wq,Vr,Vq,<-V6,<-WT];refine V3 rfl λ g _=>?_;by_cases hA:A g<;>by_cases hB:B g<;>by_cases hC:C g<;>by_cases hD:D g<;>simp only[hA,hB,hC,hD,T,F,Va,or_true,VO,VE,VP,implies_true,Wf,We,↓reduceIte]<;>norm_num
  have d (a b c d:Bool):N a b d c=N a b c d/\N b a c d=N a b c d/\N c d a b=N a b c d:=by
   have h:=FL O (E T) (k a) (k b) (k c) (k d);dsimp only[N,H,V]
   exact⟨congrArg Nat.cast ((congrArg Finset.card (by ext g;simp only[Lo,E,k])).trans h.1),
    congrArg Nat.cast ((congrArg Finset.card (by ext g;simp only[Lo,E,k])).trans h.2.1),
    congrArg Nat.cast ((congrArg Finset.card (by ext g;simp only[Lo,E,k])).trans h.2.2)⟩
  let fP (b:Bool):=Dp (if b then KO else Jb);let fQ (b:Bool):=Dp (if b then KP else KN);let F1 x:=CR x 1
  have e (a b c d:Bool) v (hbe:JE (E8 (fP a) (fQ b) (fP c) (fQ d) JA 0 0) v=true):N a b c d=v:=by
   have AC {r:ℕ×ℕ} {w:ℕ} (h:JE r w=true):FH r=(w:ℤ):=by dsimp only[JE,FH]at h ⊢;have:=Nat.beq_eq.mp h;simp only[Vo]at this;omega
   have X x:(λ l=>IP l (List.ofFn λ _:Fin 1=>(T,x)))=F1 x:=funext λ l=>(Fu x 1 O l).symm;have s1 x:Nj (F1 x) [[(T,x)]]:=λ l=>by simp[F1,CJ,Fc,Fu x 1 O l,T]
   have Q x:La [[(T,x)]]:=λ s hs=>by simp only[List.mem_singleton]at hs;subst hs;simp
   have t x:([[(T,x)]]:Sd).length<=6:=by simp
   have AA {p q:G->Prop} [DecidablePred p] [DecidablePred q] (h:∀g,p g↔q g):((univ.filter p).card:ℤ)=((univ.filter q).card:ℤ):=
    congrArg Nat.cast (congrArg Finset.card (by ext g;simp only[Lo,h]))
   rw[show N a b c d=_ from (AA λ _=>Iff.rfl).trans (EV O (E T) (k a) (k b) (k c) (k d))];rw[show By (E T)=1 by simp[By,E,T]]
   dsimp only[E,k];simp only[X];rw[V3 (show _=ET 1 by ext q;simp[ET]) λ _ _=>rfl]
   have o:=GZ 1 (F1 a) (F1 b) (F1 c) (F1 d) [[(T,a)]] [[(T,b)]] [[(T,c)]] [[(T,d)]] (Q a) (Q b) (Q c) (Q d) (t a) (t b) (t c) (t d) (s1 a) (s1 b) (s1 c) (s1 d);have P x:BU (F1 x)=if x then KO else Jb:=by cases x<;>[exact Fi.1;exact GY.1]
   have K x:CQ (F1 x)=if x then KP else KN:=by cases x<;>[exact Mb.1;exact Mc.1]
   rw[P a,K b,P c,K d]at o;rw[<-o];dsimp only[fP,fQ,JA]at hbe;exact AC hbe
  have AG:=Kb;simp only[Ky,Vb]at AG;have W:=AG.1.1.1.1.1;rcases d T F F F with⟨_,_,_⟩;rcases d T F T F with⟨_,_,_⟩;rcases d T T T F with⟨_,_,_⟩;have:=(d T T F F).2.2;have:=(d F F T F).1;have:=(d F T T F).1;have:=(d F T T T).2.1
  have:=e T F F F 86 W.1.1.1.1;have:=e T T F F 16 W.1.1.1.2;have:=e T F T F 5 W.1.1.2;have:=e T T T F 0 W.1.2;have:=e T T T T 0 W.2
  rw[AP,AR];simp only[Nat.cast_ofNat,Vq]at *;linarith
 omega
end
end OMA.A146123Proof
namespace OMA.A146123Proof
open Finset OMA.S_oeis_a146123
section
open Finset
lemma PK{α:Type*} [Fintype α] {p:α->Prop} [DecidablePred p] {x:α}:x∈univ.filter p↔p x:=by simp
lemma R1{n:ℕ} {f:Fin n->Bool×Bool} (h:∀i:Fin n,f i=(false,false)): List.ofFn f=List.replicate n (false,false):=Uz (by simp) λ i A _=>by simp[h]
open Classical in
lemma Jw{m:ℕ} (B:Fin m->Fin m->Bool):
 let A (M:Fin m->Fin m->Bool):=(univ.filter λ g:Fin (6+m)->Fin (6+m)->Bool=>CB g=M/\DR m m g).card
 A (λ i j=>B i ⟨m-1-j.1,by omega⟩)=A B /\
 A (λ i j=>B ⟨m-1-i.1,by omega⟩ j)=A B /\
 A (λ i j=>B j i)=A B:=by
 dsimp only
 have C (f:(Fin (6+m)->Fin (6+m)->Bool)->(Fin (6+m)->Fin (6+m)->Bool)) (T:(Fin m->Fin m->Bool)->Fin m->Fin m->Bool) (hi:∀g,f (f g)=g) (hv:∀g,DR m m (f g)↔DR m m g) (hr:∀g,CB (f g)=T (CB g)) (ht:∀M,T (T M)=M):
  (univ.filter λ g=>CB g=T B/\DR m m g).card=(univ.filter λ g=>CB g=B/\DR m m g).card :=
  Wk (λ g _=>f g) (λ g h=>by rw[PK]at h ⊢;exact⟨by rw[hr,h.1,ht],(hv g).mpr h.2⟩) (λ a _ b _ h=>by rw[<-hi a,<-hi b,h])
   (λ g h=>⟨f g,by rw[PK]at h ⊢;exact⟨by rw[hr,h.1],(hv g).mpr h.2⟩,hi g⟩)
 exact⟨C DN (λ M i j=>M i ⟨m-1-j.1,by omega⟩) Gm KK (λ g=>funext λ i=>funext λ j=>by simp only[CB,DN];congr 1;exact Uf (by dsimp;omega)) (λ M=>funext λ i=>funext λ j=>congrArg (M i) (Uf (by dsimp;omega))),
  C De (λ M i j=>M ⟨m-1-i.1,by omega⟩ j) Ip NZ (λ g=>funext λ i=>funext λ j=>by simp only[CB,De];exact Vl (congrArg g (Uf (by dsimp;omega))) _) (λ M=>funext λ i=>funext λ j=>Vl (congrArg M (Uf (by dsimp;omega))) j),
  C EO (λ M i j=>M j i) GX H9 (λ _=>rfl) (λ _=>rfl)⟩
lemma RI(m:ℕ):List.ofFn (λ _:Fin m=>(false,false))=List.replicate m (false,false):=R1 λ _=>rfl
lemma HY(A:Bool) (m:ℕ) (hm:1<=m): List.ofFn (λ j:Fin m=>(decide (j.1=0),if j.1=0 then A else false)) = (true,A):: List.replicate (m-1) (false,false):=
 Uz (by simp;omega) λ i B _=>by simp only[U0]at B;simp only[U9,VB,VC];split_ifs<;>simp_all
lemma Q8(A:Bool) (m:ℕ) (hm:1<=m): List.ofFn (λ j:Fin m=>(decide (j.1=m-1),if j.1=m-1 then A else false)) = List.replicate (m-1) (false,false)++[(true,A)] :=
 Uz (by simp;omega) λ i B _=>by simp only[U0]at B;simp only[U9,VA,VB,VC,U6];split_ifs<;>simp_all<;>omega
lemma SE(m:ℕ) (hm:2<=m): List.ofFn (λ j:Fin m=>(decide (j.1=0\/j.1=1),false)) = (true,false):: (true,false):: List.replicate (m-2) (false,false):=
 Uz (by simp;omega) λ i A _=>by simp only[U0]at A;simp only[U9,VB,VC];split_ifs<;>simp_all<;>omega
lemma R2(A B:Bool) (m:ℕ) (hm:2<=m): List.ofFn (λ j:Fin m=>(decide (j.1=0\/j.1=m-1), if j.1=0 then A else if j.1=m-1 then B else false)) = (true,A):: List.replicate (m-2) (false,false)++[(true,B)] :=
 Uz (by simp;omega) λ i C _=>by simp only[U0]at C;simp only[U9,VA,VB,VC,U7,U6];split_ifs<;>simp_all<;>omega
lemma Hv(A:Bool) (m j:ℕ) (C:j < m-2): List.ofFn (λ k:Fin m=>(decide (k.1=j+1),if k.1=j+1 then A else false)) = List.replicate (j+1) (false,false)++[(true,A)]++List.replicate (m-2-j) (false,false):=
 Uz (by simp;omega) λ i B _=>by simp only[U0]at B;simp only[U9,VA,VB,VC,U5,U7,U6,U8];split_ifs<;>simp_all<;>omega
lemma Qu(m j:ℕ) (B:j < m-3): List.ofFn (λ k:Fin m=>(decide (k.1=j+1\/k.1=j+2),false)) = List.replicate (j+1) (false,false)++[(true,false),(true,false)]++List.replicate (m-3-j) (false,false):=
 Uz (by simp;omega) λ i A _=>by simp only[U0]at A;simp only[U9,VA,VB,VC,U5,U7,U6,U8];split_ifs<;>simp_all<;>omega
lemma Qv(A:Bool) (m j:ℕ) (C:j < m-3): List.ofFn (λ k:Fin m=>(decide (k.1=0\/k.1=j+2), if k.1=0 then A else if k.1=j+2 then true else false)) = (true,A):: List.replicate (j+1) (false,false)++[(true,true)]++List.replicate (m-3-j) (false,false):=
 Uz (by simp;omega) λ i B _=>by simp only[U0]at B;simp only[U9,VA,VB,VC,U5,U7,U6,U8];split_ifs<;>simp_all<;>omega
lemma Qw(m B A:ℕ) (E:A < m-4) (D:B < A+1): List.ofFn (λ k:Fin m=>(decide (k.1=B+1\/k.1=A+3), if k.1=B+1\/k.1=A+3 then true else false)) = List.replicate (B+1) (false,false)++[(true,true)] ++ List.replicate (A+1-B) (false,false)++[(true,true)]++List.replicate (m-4-A) (false,false):=
 Uz (by simp;omega) λ i C _=>by simp only[U0]at C;simp only[U9,VA,VB,VC,U5,U7,U6,U8];split_ifs<;>simp_all<;>omega
open Classical in
lemma Lb(m:ℕ) (hm:2<=m): ((univ.filter λ g:Fin (6+m)->Fin (6+m)->Bool => DR m m g/\By (CB g)=1).card:ℤ) = 24*(m:ℤ)^3+128*(m:ℤ)^2+152*(m:ℤ)-44:=by
 let F:=Fin m;let G:=Fin (6+m);let Z:=(false,false);let R:=@List.replicate (Bool×Bool);let I:F:=⟨0,by omega⟩;let T:F:=⟨m-1,by omega⟩;let H:F->Bool:=λ _=>false
 let rv (x:F):F:=⟨m-1-x.1,by omega⟩;let N (x:F):G:=⟨3+x.1,by omega⟩
 let J (j:Fin (m-2)):F:=⟨j.1+1,by omega⟩;let V:=DQ m (by omega)
 let M (p:F×F):F->F->Bool:=λ i j=>decide ((i,j)=p);let C p:=(univ.filter λ g=>CB g=M p/\DR m m g).card;let vo p a b c d:=univ.filter λ g=>CB g=M p/\V g a b c d;let sI (n j:ℕ):=R (j+1) Z++[(true,true)]++R (n-2-j) Z;let Q:=B9;let C0:=CR false;let CN:=CR true;let IN:=DU true;have Av p:By (M p)=1:=by simp only[By,M];rw[Wd p.1 (λ _ _ h=>WK λ _ _=>by simp[Uo,h]) (by simp),Wd p.2 (λ _ _ h=>by simp[Uo,h]) (by simp)];simp
 have hp:(univ.filter λ g:G->G->Bool=>DR m m g/\By (CB g)=1).card = ∑p,C p:=by
  rw[<-WW]
  . congr 1;ext g;simp only[WX,V5,VD,PK]
    exact⟨λ⟨hv,K⟩=>let ⟨p,ht,hu⟩:=Ec K;⟨p,funext λ i=>funext λ j=>by by_cases h:(i,j)=p;simp[M,h,h ▸ ht];cases hc:CB g i j;simp[M,h];exact absurd (hu (i,j) h) (by simp[hc]),hv⟩,λ⟨p,hM,hv⟩=>⟨hv,hM ▸ Av p⟩⟩
  . intro p _ q _ h;dsimp[Function.onFun];rw[WR];intro g a b;rw[PK]at a b;have:=Vl (Vl (a.1.symm.trans b.1) p.1) p.2;simp[M,h]at this
 have AF (p:F×F) g (hM:CB g=M p):
  DR m m g↔V g H H H H/\((p.1.1=0/\DY g 2 p.2=true)\/(p.1.1=m-1/\D4 g 0 p.2=true)\/(p.2.1=0/\Dr g p.1 2=true)\/(p.2.1=m-1/\Eg g p.1 0=true)):=by
  have hc i j:g (N i) (N j)=decide ((i,j)=p):=Vl (Vl hM i) j;have As:g (N p.1) (N p.2)=true:=by simpa using hc p.1 p.2
  have hF a b (h:(a,b)≠p):g (N a) (N b)=false:=by rw[hc];simp[h]
  have Ay:(∃q,Ce (N p.1,N p.2) q/\g q.1 q.2=true)↔((p.1.1=0/\DY g 2 p.2=true)\/(p.1.1=m-1/\D4 g 0 p.2=true)\/(p.2.1=0/\Dr g p.1 2=true)\/(p.2.1=m-1/\Eg g p.1 0=true)):=by
   refine⟨λ⟨⟨y,z⟩,ha,hq⟩=>?_,λ h=>?_⟩
   . by_cases Ax:3<=y.1/\y.1<3+m/\3<=z.1/\z.1<3+m
     . have K:=hF ⟨y.1-3,by omega⟩ ⟨z.1-3,by omega⟩ λ e=>by have W:=congrArg (·.1.1) e;have X:=congrArg (·.2.1) e;rcases ha with⟨K,S | S⟩ | ⟨K,S | S⟩<;>(have:=congrArg Fin.val K;dsimp[N]at *;omega)
       exact Bool.noConfusion ((by convert K using 2<;>exact Uf (by dsimp[N];omega):g y z=false).symm.trans hq)
     . have rg {a b:G} (K:a.1=y.1:=by dsimp;omega) (S:b.1=z.1:=by dsimp;omega):g a b=true:=by rwa[Uf K,Uf S]
       rcases ha with⟨K,S | S⟩ | ⟨K,S | S⟩<;>replace K:=congrArg Fin.val K<;>dsimp[N]at K S
       . exact Or.inr <| Or.inr <| Or.inr ⟨by omega,rg⟩
       . exact Or.inr <| Or.inr <| Or.inl ⟨by omega,rg⟩
       . exact Or.inr <| Or.inl ⟨by omega,rg⟩
       . exact Or.inl ⟨by omega,rg⟩
   . rcases h with⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
     . exact⟨(⟨2,by omega⟩,_),Or.inr ⟨rfl,by dsimp[N];omega⟩,h⟩
     . exact⟨(⟨3+m,by omega⟩,_),Or.inr ⟨rfl,by dsimp[N];omega⟩,h⟩
     . exact⟨(_,⟨2,by omega⟩),Or.inl ⟨rfl,by dsimp[N];omega⟩,h⟩
     . exact⟨(_,⟨3+m,by omega⟩),Or.inl ⟨rfl,by dsimp[N];omega⟩,h⟩
  refine⟨λ⟨hbs,hn⟩=>⟨⟨hbs,by simp[H],by simp[H],by simp[H],by simp[H],λ q _=>hn q⟩,Ay.mp <| let ⟨q,ha,e⟩:=hn (N p.1,N p.2);⟨q,ha,e.trans As⟩⟩,
   λ⟨⟨hbs,_,_,_,_,hn⟩,hok⟩=>⟨hbs,λ⟨q1,q2⟩=>?_⟩⟩
  by_cases Ax:3<=q1.1/\q1.1<3+m/\3<=q2.1/\q2.1<3+m
  . let y:F:=⟨q1.1-3,by omega⟩;let z:F:=⟨q2.1-3,by omega⟩
    rw[show (q1,q2)=(N y,N z) by ext<;>dsimp[y,z,N]<;>omega]
    by_cases Ah:(y,z)=p
    . rcases Ay.mpr hok with⟨r,ha,hr⟩;rw[show (N y,N z)=(N p.1,N p.2) by cases Ah;rfl];exact⟨r,ha,hr.trans As.symm⟩
    . let d (x:F):F:=⟨if x.1+1 < m then x.1+1 else x.1-1,by split_ifs<;>omega⟩
      have hd x:(N x).1+1=(N (d x)).1\/(N (d x)).1+1=(N x).1:=by dsimp[N,d];split_ifs<;>omega
      by_cases K:(y,d z)≠p
      . exact⟨(N y,N (d z)),Or.inl ⟨rfl,hd z⟩,(hF y (d z) K).trans (hF y z Ah).symm⟩
      . exact⟨(N (d y),N z),Or.inr ⟨rfl,hd y⟩,(hF (d y) z λ S=>by have:=congrArg (·.1.1) (S.trans (not_not.mp K).symm);dsimp[d]at this;split_ifs at this<;>omega).trans (hF y z Ah).symm⟩
  . exact hn (q1,q2) Ax
 have A0:(∑p,C p)=4*C (I,I)+4 * ∑j,C (I,J j):=by
  have AH a b:C (a,rv b)=C (a,b)/\C (rv a,b)=C (a,b)/\C (b,a)=C (a,b):=by
   have h:=Jw (M (a,b));have K:(λ i j=>M (a,b) i (rv j))=M (a,rv b):=funext λ i=>funext λ j=>by simp only[M,rv,VH,Um];exact⟨λ⟨W,X⟩=>⟨W,Uf (by have:=congrArg Fin.val X;dsimp at this ⊢;omega)⟩,λ⟨W,X⟩=>⟨W,Uf (by have:=congrArg Fin.val X;dsimp at this ⊢;omega)⟩⟩
   have S:(λ i j=>M (a,b) (rv i) j)=M (rv a,b):=funext λ i=>funext λ j=>by simp only[M,rv,VH,Um];exact⟨λ⟨W,X⟩=>⟨Uf (by have:=congrArg Fin.val W;dsimp at this ⊢;omega),X⟩,λ⟨W,X⟩=>⟨Uf (by have:=congrArg Fin.val W;dsimp at this ⊢;omega),X⟩⟩
   have h3:(λ i j=>M (a,b) j i)=M (b,a):=funext λ i=>funext λ j=>by simp[M,and_comm]
   rw[K,S,h3]at h;exact h
  have Ar (f:F->ℕ):(∑i,f i)=f I+f T + ∑j,f (J j):=by
   have hs:(univ:Finset F)=insert I (insert T (univ.image J)):=by ext i;simp only[V5,V7,WQ,VD,true_iff];by_cases h0:i.1=0;exact Or.inl (Uf h0);by_cases K:i.1=m-1;exact Or.inr (Or.inl (Uf K));exact Or.inr (Or.inr ⟨⟨i.1-1,by omega⟩,Uf (by dsimp[J];omega)⟩)
   rw[hs,WA (by simp only[V7,WQ,V5,VD,not_or,not_exists];exact⟨λ h=>by have:=congrArg Fin.val h;dsimp[I,T]at this;omega,λ x h=>by have:=congrArg Fin.val h;dsimp[I,J]at this;omega⟩),
    WA (by simp only[WQ,V5,VD,not_exists];exact λ x h=>by have:=congrArg Fin.val h;dsimp[T,J]at this;omega),
    sum_image (λ _ _ _ _ h=>Uf (by have:=congrArg Fin.val h;dsimp[J]at this;omega))];omega
  rw[Vz,Ar];simp_rw[Ar];have A6 (i:Fin (m-2)): ∑j,C (J i,J j)=0:=WK λ j _=>by simp only[C,WI,WJ,PK];rintro g ⟨hM,hv⟩;have:=(AF _ g hM).mp hv;dsimp[J]at this;omega
  have r0:rv I=T:=rfl;have c0:=AH I I;have K j:C (T,J j)=C (I,J j)/\C (J j,I)=C (I,J j)/\C (J j,T)=C (I,J j):=⟨r0 ▸ (AH I (J j)).2.1,(AH I (J j)).2.2,(r0 ▸ (AH (J j) I).1).trans (AH I (J j)).2.2⟩;simp_rw[A6,(K _).1,(K _).2.1,(K _).2.2,r0 ▸ c0.1,r0 ▸ c0.2.1,(r0 ▸ (AH I T).2.1).trans (r0 ▸ c0.1),VU];rw[show (∑x:Fin (m-2),(C (I,J x)+C (I,J x)))=2 * ∑j:Fin (m-2),C (I,J j) by rw[V6,two_mul]];ring
 let o s:Fin 26->Xj Tet:=λ l=>C4 2 (Bx l.1) (Bw l.1) s;let Y A B E D:ℤ:=∑q∈ET 1,DB A B E D 1 q.1.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1;let N0 n:=Y (CN n) (Q n) (C0 n) (Q n);let NN n:=Y (CN n) (Q n) (CN n) (Q n);let ED n:=Y (IN n) (Q n) (Q n) (Q n);have Ab:o (R m Z)=Q m:=funext λ l=>(Ef m (by omega) l).symm
 have Aj b:o ((true,b):: R (m-1) Z)=CR b m:=funext λ l=>(Fu b m (by omega) l).symm
 have AZ p a b c d {s1 s2 s3 s4} (W:List.ofFn (λ j=>(M p I j,a j))=s1) (X:List.ofFn (λ j=>(M p T j,b j))=s2)
  (e3:List.ofFn (λ i=>(M p i I,c i))=s3) (e4:List.ofFn (λ i=>(M p i T,d i))=s4):
  ((vo p a b c d).card:ℤ)=Y (o s1) (o s2) (o s3) (o s4):=by
  have h:=EV (by omega:1<=m) (M p) a b c d
  dsimp only[vo,V,Y,o];rw[h,Av,V3 (show _=ET 1 by ext q;simp[ET]) λ _ _=>rfl]
  simp only[show (⟨0,by omega⟩:F)=I from rfl,show (⟨m-1,by omega⟩:F)=T from rfl,W,X,e3,e4]
 have A5:(C (I,I):ℤ)=2*N0 m-NN m:=by
  let u:F->Bool:=λ k=>decide (k=I);let O:=(I,I);have AV a b:M O a b=M O b a:=by simp[M,O,and_comm]
  have At:=card_union_add_card_inter (vo O u H H H) (vo O H H u H)
  rw[show vo O u H H H ∪ vo O H H u H=univ.filter λ g=>CB g=M O/\DR m m g by
   ext g;simp only[WP,vo,V,DQ,PK,u,H,Va,IsEmpty.forall_iff,implies_true,VD,decide_eq_true_eq,forall_eq]
   exact⟨λ h=>h.elim (λ⟨hM,a,b,c⟩=>⟨hM,(AF O g hM).mpr ⟨⟨a,by simp[H],by simp[H],by simp[H],by simp[H],c⟩,Or.inl ⟨rfl,by rwa[hM]at b⟩⟩⟩)
     (λ⟨hM,a,b,c⟩=>⟨hM,(AF O g hM).mpr ⟨⟨a,by simp[H],by simp[H],by simp[H],by simp[H],c⟩,Or.inr <| Or.inr <| Or.inl ⟨rfl,by rwa[hM]at b⟩⟩⟩),
    λ⟨hM,hv⟩=>by rcases (AF O g hM).mp hv with⟨⟨a,_,_,_,_,c⟩,⟨_,h⟩ | ⟨b,_⟩ | ⟨_,h⟩ | ⟨b,_⟩⟩;exact Or.inl ⟨hM,a,by rwa[hM],c⟩;(dsimp[O,I]at b;omega);exact Or.inr ⟨hM,a,by rwa[hM],c⟩;(dsimp[O,I]at b;omega)⟩,
   show vo O u H H H ∩ vo O H H u H=vo O u H u H by ext g;simp only[mem_inter,vo,V,DQ,PK];tauto,
   show (vo O H H u H).card=(vo O u H H H).card by have h:=(FL (by omega:1<=m) (M O) u H H H).2.2;rwa[show (λ i j=>M O j i)=M O by funext i j;exact AV j i]at h]at At
  have t1:List.ofFn (λ j=>(M O I j,u j))=(true,true):: R (m-1) Z:=by convert HY true m (by omega) using 2;funext k;by_cases hk:k.1=0;simp[M,O,I,u,show k=I from Uf hk];simp[M,O,I,u,show k≠I from λ h=>hk (congrArg Fin.val h),hk]
  have zB:List.ofFn (λ j=>(M O T j,H j))=R m Z:=R1 λ _=>by simp[M,O,I,T,H,show T≠I from λ h=>by have:=congrArg Fin.val h;dsimp[I,T]at this;omega]
  have K:=AZ O u H H H t1 zB (by convert HY false m (by omega) using 2;funext i;by_cases hi:i.1=0;simp[M,O,I,H,show i=I from Uf hi];simp[M,O,I,H,show i≠I from λ h=>hi (congrArg Fin.val h),hi]) (by simpa only[AV] using zB)
  have S:=AZ O u H u H t1 zB (by simpa only[AV] using t1) (by simpa only[AV] using zB)
  rw[Aj,Aj,Ab]at K;rw[Aj,Ab]at S;dsimp only[C,N0,NN,C0,CN,O]at At K S ⊢;omega
 have BQ:((∑j:Fin (m-2),C (I,J j):ℕ):ℤ)=ED m:=by
  rw[Vs,show ED m = ∑j:Fin (m-2),Y (o (sI m j.1)) (Q m) (Q m) (Q m) by
   dsimp only[ED,Y];rw[WC];refine V3 rfl λ q _=>?_;have BT:IN m=λ l=>CJ (((List.range (m-2)).map λ j=>o (sI m j)).map (· l)):=funext λ l=>by dsimp only[IN];rw[Dy true m hm l,Up];rfl
   rw[BT,Gw,Up,Ul (λ j=>DB (o (sI m j)) (Q m) (Q m) (Q m) 1 q.1.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1)];induction (m-2)<;>simp_all [Ww,sum_range_succ]]
  refine V3 rfl λ j _=>?_;let pj:=(I,J j);let ej:F->Bool:=λ k=>decide (k=J j)
  have BP:univ.filter (λ g=>CB g=M pj/\DR m m g)=vo pj ej H H H:=by
   ext g;simp only[vo,V,DQ,PK,ej,H,Va,IsEmpty.forall_iff,implies_true,VD,decide_eq_true_eq,forall_eq]
   exact⟨λ⟨hM,hv⟩=>by rcases (AF pj g hM).mp hv with⟨⟨a,_,_,_,_,c⟩,⟨_,h⟩ | ⟨b,_⟩ | ⟨b,_⟩ | ⟨b,_⟩⟩;exact⟨hM,a,by rw[hM];simpa[M,pj,I] using h,c⟩;all_goals (dsimp[pj,I,J]at b;omega),
    λ⟨hM,a,b,c⟩=>⟨hM,(AF pj g hM).mpr ⟨⟨a,by simp[H],by simp[H],by simp[H],by simp[H],c⟩,Or.inl ⟨rfl,by rw[hM]at b;simpa[M,pj,I] using b⟩⟩⟩⟩
  have K:=AZ pj ej H H H
   (by convert Hv true m j.1 j.isLt using 2;funext k;by_cases hk:k.1=j.1+1;simp[M,pj,ej,J,show k=J j from Uf hk];simp[M,pj,ej,J,show k≠J j from λ h=>hk (congrArg Fin.val h),hk])
   (R1 λ _=>by simp[M,pj,I,T,H,show T≠I from λ h=>by have:=congrArg Fin.val h;dsimp[I,T]at this;omega])
   (R1 λ _=>by simp[M,pj,I,J,H,show I≠J j from λ h=>by have:=congrArg Fin.val h;dsimp[I,J]at this;omega])
   (R1 λ _=>by simp[M,pj,T,J,H,show T≠J j from λ h=>by have:=congrArg Fin.val h;dsimp[T,J]at this;omega])
  dsimp only[C];rw[BP,K,Ab]
 have AY:=Kb;simp only[Ky,Vb]at AY;rcases AY with⟨⟨⟨⟨⟨_,BF⟩,hnn3⟩,hnn4⟩,hnn5⟩,hnn6⟩;have Ai:=Nk;simp only[NP,Vb]at Ai;rcases Ai with⟨⟨⟨⟨⟨⟨⟨⟨⟨Az,A2⟩,hn04⟩,hn05⟩,hn06⟩,hed3⟩,hed4⟩,hed5⟩,hed6⟩,hed7⟩;rcases El with⟨_,_,p3,p4,p5,p6,p7,_⟩;rcases GP with⟨_,q2,q3,q4,q5,q6,q7,_⟩;rcases Fi with⟨_,c2,c3,c4,c5,c6,_⟩;rcases GY with⟨_,n2,n3,n4,n5,n6,_⟩;rcases GQ with⟨i3,i4,i5,i6,i7⟩;let sp (F:Fin 26->Xj Tet):=∃L:List (List (Bool×Bool)),(∀s∈L,1<=s.length/\s.length<=9)/\L.length<=6/\∀l,F l=CJ (L.map λ s=>o s l);have Au F s (hl:1<=s.length/\s.length<=9) (h:∀l,F l=o s l):sp F:=⟨[s],by simpa,by simp,λ l=>by simp[CJ,Fc,h l]⟩
 have AD n (h:1<=n/\n<=9:=by omega):sp (Q n):=Au _ _ (by simp;omega) (Ef n h.1)
 have AU b n (h:1<=n/\n<=9:=by omega):sp (CR b n):=Au _ _ (by simp;omega) (Fu b n h.1)
 have Ac {F1 F2 F3 F4 a b c d} {v:ℕ} {t:ℤ}:sp F1->sp F2->sp F3->sp F4->BU F1=a->CQ F2=b->BU F3=c->CQ F4=d ->
  (JE (E8 (Dp a) (Dp b) (Dp c) (Dp d) JA 0 0) v=true)->(ht:(v:ℤ)=t:=by norm_num)->Y F1 F2 F3 F4=t :=
  λ⟨_,a1,b1,c1⟩ ⟨_,a2,b2,c2⟩ ⟨_,a3,b3,c3⟩ ⟨_,a4,b4,c4⟩ W X e3 e4 hbe ht=>by
   have BM {r:ℕ×ℕ} {w:ℕ} (h:JE r w=true):FH r=(w:ℤ):=by dsimp only[JE,FH]at h ⊢;have:=Nat.beq_eq.mp h;simp only[Vo]at this;omega
   have h:=GZ 1 F1 F2 F3 F4 _ _ _ _ a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4;rw[W,X,e3,e4]at h;dsimp only[JA]at hbe;exact h.symm.trans ((BM hbe).trans ht)
 have AO {n:ℕ} {a b:Xj Xk} {v:ℕ} {t:ℤ} (W:BU (CN n)=a) (X:CQ (Q n)=b) (e:JE (E8 (Dp a) (Dp b) (Dp a) (Dp b) JA 0 0) v=true) (h:1<=n/\n<=9:=by omega) (ht:(v:ℤ)=t:=by norm_num):NN n=t:=Ac (AU _ _ h) (AD _ h) (AU _ _ h) (AD _ h) W X W X e ht
 have AN {n:ℕ} {a b c:Xj Xk} {v:ℕ} {t:ℤ} (W:BU (CN n)=a) (X:BU (C0 n)=b) (e3:CQ (Q n)=c) (e:JE (E8 (Dp a) (Dp c) (Dp b) (Dp c) JA 0 0) v=true) (h:1<=n/\n<=9:=by omega) (ht:(v:ℤ)=t:=by norm_num):N0 n=t:=Ac (AU _ _ h) (AD _ h) (AU _ _ h) (AD _ h) W e3 X e3 e ht
 have AP {n:ℕ} {a b c:Xj Xk} {v:ℕ} {t:ℤ} (W:BU (IN n)=a) (X:BU (Q n)=b) (e3:CQ (Q n)=c) (e:JE (E8 (Dp a) (Dp c) (Dp b) (Dp c) JA 0 0) v=true) (h:3<=n/\n<=8:=by omega) (ht:(v:ℤ)=t:=by norm_num):ED n=t :=
  Ac ⟨(List.range (n-2)).map (sI n),λ s hs=>by rcases List.mem_map.mp hs with⟨j,hj,rfl⟩;simp[sI,R]at hj ⊢;omega,by simp;omega,λ l=>by dsimp only[IN];rw[Dy true n (by omega) l,Up];rfl⟩ (AD _) (AD _) (AD _) W e3 X e3 e ht
 let Dn (F:ℕ->Fin 26->Xj Tet) d k m0:=∀n ≥ m0,∀l:Fin 26,∀s<26,∀a b c,a+b+c<=k->DP d (λ t=>(((F t l).get s).get a b c:ℤ)) n=0;let D3 (F:ℕ->Fin 26->Xj Tet) (d:ℕ->ℕ):=∀l:Fin 26,∀s<26,∀a b c,a+b+c<=3->∀n,4<=n->DP (d (a+b+c)+1) (λ t=>(((F t l).get s).get a b c:ℤ)) n=0;have dS {F} k (K:Dn F 1 k 3) (S:Dn F 2 3 4):D3 F (λ p=>if p<=k then 0 else 1):=λ l s hs a b c h3 n hn=>by dsimp only;split_ifs with h;exact K n (by omega) l s hs a b c h;exact S n hn l s hs a b c h3
 let U (p:ℕ):=if p<=1 then 0 else 1;let AG (p:ℕ):=if p<=2 then 0 else 1;let AL (p:ℕ):=if p=0 then 0 else if p<=2 then 1 else 2;have dP:D3 Q U:=dS (F:=Q) 1 (λ n hn=>Fv n (by omega)) JM
 have d0:D3 C0 U:=dS (F:=C0) 1 Ib QQ;have dN:D3 CN AG:=dS (F:=CN) 2 Ht QR;have dI:D3 IN AL:=λ l s hs a b c h3 n hn=>by dsimp only[AL];split_ifs with K S;exact LF n hn l s hs a b c K;exact JN n hn l s hs a b c S;exact Od n hn l s hs a b c h3
 have hD D {F1 F2 F3 F4} (d1 d2 d3 d4:ℕ->ℕ) (P:ℕ->ℤ) (K:D3 F1 d1) (S:D3 F2 d2) (h3:D3 F3 d3) (h4:D3 F4 d4) (hP:∀n,4<=n->DP (D+1) P n=0)
  (hb:∀j < D+1,Y (F1 (4+j)) (F2 (4+j)) (F3 (4+j)) (F4 (4+j))=P (4+j)) (hlo:m<4->Y (F1 m) (F2 m) (F3 m) (F4 m)=P m)
  (hd:∀s s' t t',s+t<=3->s'+t'<=3->d1 s+d2 s'+d3 t+d4 t'<=D):Y (F1 m) (F2 m) (F3 m) (F4 m)=P m :=
  if hm4:4<=m then GF (D+1) 4 _ P (Gc (sMC:=1) (m0:=4) (D:=D) F1 F2 F3 F4 d1 d2 d3 d4 K S h3 h4 hd) hP hb m hm4 else hlo (by omega)
 have BI:NN m=2*(m:ℤ)+3:=hD 2 AG U AG U (λ n=>2*(n:ℤ)+3) dN dP dN dP (λ n _=>by simpa using Ki 0 2 3 n) (λ j hj=>by interval_cases j;exact AO n4 q4 hnn4;exact AO n5 q5 hnn5;exact AO n6 q6 hnn6) (λ Aw=>by rcases (by omega:m=2\/m=3) with h | h<;>rw[h];exact AO n2 q2 BF;exact AO n3 q3 hnn3) (by intros;dsimp only[U,AG];split_ifs<;>omega)
 have BN:N0 m=6*(m:ℤ)^2+30*(m:ℤ)+40:=hD 2 AG U U U (λ n=>6*(n:ℤ)^2+30*(n:ℤ)+40) dN dP d0 dP (λ n _=>Ki 6 30 40 n) (λ j hj=>by interval_cases j;exact AN n4 c4 q4 hn04;exact AN n5 c5 q5 hn05;exact AN n6 c6 q6 hn06) (λ Aw=>by rcases (by omega:m=2\/m=3) with h | h<;>rw[h];exact AN n2 c2 q2 Az;exact AN n3 c3 q3 A2) (by intros;dsimp only[U,AG];split_ifs<;>omega)
 have BR:ED m=6*(m:ℤ)^3+20*(m:ℤ)^2-20*(m:ℤ)-88:=hD 3 AL U U U (λ n=>6*(n:ℤ)^3+20*(n:ℤ)^2-20*(n:ℤ)-88) dI dP dP dP (λ n _=>by simpa[sub_eq_add_neg] using L5 6 20 (-20) (-88) n) (λ j hj=>by interval_cases j;exact AP i4 p4 q4 hed4;exact AP i5 p5 q5 hed5;exact AP i6 p6 q6 hed6;exact AP i7 p7 q7 hed7)
  (λ Aw=>by rcases (by omega:m=2\/m=3) with h | h<;>rw[h];(rw[show Y (IN 2) (Q 2) (Q 2) (Q 2)=0 from WK λ _ _=>by rw[show IN 2=λ _=>Vec26.zero by funext l;simp[IN,DU,Dj,EU],JD]];norm_num);exact AP i3 p3 q3 hed3) (by intros;dsimp only[U,AL];split_ifs<;>omega)
 rw[hp,A0];push_cast;rw[<-Vs,A5,BQ,BI,BN,BR];ring
end
section
open Finset
def RJ(q2:List QuadArgs) (a b d e:Xj Tet5U):ℤ :=
 FH (E8 a b d e q2 0 0)
def Qb(q2:List QuadArgs) (H A:Xj Tet5U) (c d e f g h i j k l m n o p q r s t:Xj Xk):ℤ :=
 let K:=Dp;let D:=K c;let S:=K d;let C:=K e;let E:=K f;let J:=K g;let F:=K h;let U:=K i;let T:=K j;let P:=K k;let N:=K l;let L:=K m;let R:=K n;let I:=K o;let G:=K p;let M:=K q;let O:=K r;let cs:=K s;let Q:=K t;let B:=RJ q2
 8*B U A D A+4*B M A H A+4*B H A R A +
 4*(B L A D S+B T A C E+B L A C E+2*B P A D E-2*B L A D E-2*B N A C E) +
 2*(2*B C F D J+2*B C J D F-4*B C F C J+B C F C F) +
 8*(B cs A D A+B O A C A-B cs A C A+B C G D A+B D G C A-B C G C A) +
 4*B Q A H A+2*B I G H A+4*B I A I A
def PL:Bool :=
 let K:=Dp;let q2:=(Jp 2).map (E6 2);let E:=RJ q2;let R:=Qb q2;let C:=K KL;let A:=K Iu;let D:=K Rf;let B:=K Rl
 let IQ:=2*E A B C D+2*E A D C B -
  4*E A B A D+E A B A B
 let J:=K GO;let I:=K HV;let H:=K Gf;let G:=K HW;let F:=K G2;let L:=K HX
 (E (K QH) (K G3) C (K P8)==142)&&(IQ==0) &&
 (E J I J I==228)&&(E H G H G==334)&&(E F L F L==460) &&
 (R J I IE P9 HT QD Rg Rm QI Ou Oz O4 O9 QJ KT QK Km Jz J1 Kn==2752) &&
 (R H G Ho QA G4 QE Rh Rn LC Ov O0 O5 PA KQ Hp QL Jc Iw Iy Hr==6740) &&
 (R F L It QB IF QF Ri Ro LD Ow O1 O6 PB KR Hq QM Jd Ix Iz Jf==13024) &&
 (R (K JK) (K Ia) KM QC Iv QG Rj Rp OB Ox O2 O7 PC KS KU QN Je J0 LW MY==22096) &&
 (R (K J8) (K LB) Ra Rb Rc Re Rk Rq Rr Oy O3 O8 PD Nd LS QO MX OD OE MZ==34448)
lemma Og:PL=true:=by decide +kernel
lemma Mm{m:ℕ} (hm:2<=m) {g:Fin (6+m)->Fin (6+m)->Bool} {V U Z W:Fin m->Bool} (o:DQ m (by omega) g V U Z W) (P:By (CB g)=2) (i j:Fin m) (K:CB g i j=false): ∃q,Ce (⟨3+i.1,by omega⟩,⟨3+j.1,by omega⟩) q/\g q.1 q.2=false:=by
 let F:=Fin m;let G:=Fin (6+m);let A (x:F):G:=⟨3+x.1,by omega⟩;let z:F:=⟨0,by omega⟩
 have C (g':G->G->Bool) (a b c d:F->Bool) (hv':DQ m (by omega) g' a b c d)
     (hmc':By (CB g')=2) (h00F:CB g' z z=false):∃q,Ce (⟨3,by omega⟩,⟨3,by omega⟩) q/\g' q.1 q.2=false:=by
  by_contra hnone;push Not at hnone
  have N:DY g' 2 z=true:=Vk (hnone (⟨2,by omega⟩,⟨3,by omega⟩) (Or.inr ⟨rfl,Or.inr rfl⟩))
  have AB:Dr g' z 2=true:=Vk (hnone (⟨3,by omega⟩,⟨2,by omega⟩) (Or.inl ⟨rfl,Or.inr rfl⟩))
  have l {h w} (M:Fin h->Fin w->Bool) r c (he:M r c=true):1<=By M:=by have D:(M r c).toNat<=By M:=(Wb (f:=λ v=>(M r v).toNat) (λ _ _=>Wi _) (V5 c)).trans (Wb (f:=λ r'=>∑v,(M r' v).toNat) (λ _ _=>Wi _) (V5 r));rwa[he]at D
  have AE:=HF hv'.1;have:=l _ _ _ N;have:=l _ _ _ AB;rcases hv'.2.2.2.2.2 (⟨2,by omega⟩,⟨3,by omega⟩) (by dsimp;omega) with⟨⟨qi,qj⟩,hadj,hqeq⟩
  have O:g' qi qj=true:=hqeq.trans N;rcases Ec (by omega:By (DY g')=1) with⟨pTC,_,hu⟩
  have u:pTC=(2,z):=by by_contra hne;rw[hu _ (Ne.symm hne)]at N;exact Bool.noConfusion N
  have H (r:Fin 3) (c:F) (hne:(r,c)≠(2,z)) (ht:DY g' r c=true):False:=by rw[hu (r,c) (u ▸ hne)]at ht;exact Bool.noConfusion ht
  rcases hadj with⟨T,S | S⟩ | ⟨S,T | T⟩
  · exact H 2 ⟨1,by omega⟩ (by intro h;have:=congrArg (·.2.1) h;dsimp[z]at this;omega) (by simp only[DY];convert O using 2;exact Uf (by have:=congrArg Fin.val T;dsimp at this ⊢;omega);exact Uf (by dsimp at S ⊢;omega))
  · have:=l (DM g') 2 2 (by simp only[DM];convert O using 2;exact Uf (by have:=congrArg Fin.val T;dsimp at this ⊢;omega);exact Uf (by dsimp at S ⊢;omega));omega
  · have t:CB g' z z=true:=by simp only[CB];convert O using 2;exact Uf (by dsimp[z]at T ⊢;omega);exact Uf (by have:=congrArg Fin.val S;dsimp[z]at this ⊢;omega)
    rw[h00F]at t;exact Bool.noConfusion t
  · exact H 1 z (by intro h;have:=congrArg (·.1.1) h;dsimp at this;omega) (by simp only[DY];convert O using 2;exact Uf (by dsimp at T ⊢;omega);exact Uf (by have:=congrArg Fin.val S;dsimp[z]at this ⊢;omega))
 have L (p1 p2 p3:F×F) (a1:Ce (A i,A j) (A p1.1,A p1.2)) (a2:Ce (A i,A j) (A p2.1,A p2.2)) (a3:Ce (A i,A j) (A p3.1,A p3.2))
     (h12:p1≠p2) (h13:p1≠p3) (h23:p2≠p3):
     ∃q,Ce (A i,A j) q/\g q.1 q.2=false:=by
  by_contra hnone;push Not at hnone
  have gt (p:F×F) (ha:Ce (A i,A j) (A p.1,A p.2)):CB g p.1 p.2=true:=Vk (hnone _ ha);have X:=sum_le_sum_of_subset (f:=λ p:F×F=>(CB g p.1 p.2).toNat) (subset_univ ({p1,p2,p3}:Finset _));rw[WA (by simp[h12,h13]),WA (by simp[h23]),WB,gt p1 a1,gt p2 a2,gt p3 a3]at X
  simp only[XB]at X;have : ∑p:F×F,(CB g p.1 p.2).toNat=By (CB g):=Vz _;omega
 have Y (f:F->ℕ): ∑k:F,f ⟨m-1-k.1,by omega⟩ = ∑k:F,f k :=
  WE (λ k _=>⟨m-1-k.1,by omega⟩) (λ _ _=>V5 _) (λ _ _ _ _ h=>Uf (by have:=congrArg Fin.val h;dsimp at this;omega)) (λ k _=>⟨⟨m-1-k.1,by omega⟩,V5 _,Uf (by dsimp;omega)⟩) (λ _ _=>rfl)
 have Q (g':G->G->Bool):By (CB (DN g'))=By (CB g'):=by simp only[By,CB,DN];exact V3 rfl λ r _=>(Y λ c=>(g' (A r) (A c)).toNat) ▸ V3 rfl λ _ _=>by congr 2;exact Uf (by dsimp[A];omega)
 have R (g':G->G->Bool):By (CB (De g'))=By (CB g'):=by simp only[By,CB,De];exact (Y λ r=>∑c:F,(g' (A r) (A c)).toNat) ▸ V3 rfl λ _ _=>V3 rfl λ _ _=>by congr 2;exact Uf (by dsimp[A];omega)
 have J {g':G->G->Bool} {a b:G} (h:∃q,Ce (a,⟨5+m-b.1,by omega⟩) q/\DN g' q.1 q.2=false):∃q,Ce (a,b) q/\g' q.1 q.2=false :=
  let ⟨⟨qi,qj⟩,ha,hq⟩:=h;⟨(qi,⟨5+m-qj.1,by omega⟩),by rcases ha with⟨D,E | E⟩ | ⟨E,D⟩;exact Or.inl ⟨D,by dsimp at E ⊢;omega⟩;exact Or.inl ⟨D,by dsimp at E ⊢;omega⟩;exact Or.inr ⟨Uf (by simp[Ue]at E ⊢;omega),D⟩,by simpa[DN] using hq⟩
 have I {g':G->G->Bool} {a b:G} (h:∃q,Ce (⟨5+m-a.1,by omega⟩,b) q/\De g' q.1 q.2=false):∃q,Ce (a,b) q/\g' q.1 q.2=false :=
  let ⟨⟨qi,qj⟩,ha,hq⟩:=h;⟨(⟨5+m-qi.1,by omega⟩,qj),by rcases ha with⟨D,E⟩ | ⟨E,D | D⟩;exact Or.inl ⟨Uf (by simp[Ue]at D ⊢;omega),E⟩;exact Or.inr ⟨E,by dsimp at D ⊢;omega⟩;exact Or.inr ⟨E,by dsimp at D ⊢;omega⟩,by simpa[De] using hq⟩
 have B {p q:F×F} (h:p.1.1≠q.1.1\/p.2.1≠q.2.1):p≠q:=λ e=>by subst e;exact h.elim (λ x=>x rfl) (λ x=>x rfl)
 by_cases AD:i.1=0
 · by_cases s:j.1=0
   · simpa[AD,s] using C g V U Z W o P (by rw[<-K];congr 1<;>exact Uf (by dsimp[z];try omega))
   · by_cases AA:j.1=m-1
     · apply J;have n:=C (DN g) _ _ _ _ ((Fb (by omega:1<=m) g _ _ _ _).mpr o) (by rw[Q,P]) (by simp only[CB,DN]at K ⊢;rw[<-K];congr 1<;>exact Uf (by dsimp[z];try omega))
       rwa[show (⟨3,by omega⟩,⟨3,by omega⟩)=(⟨3+i.1,by omega⟩,⟨5+m-(3+j.1),by omega⟩) from Un (Uf (by dsimp;omega)) (Uf (by dsimp;omega))]at n
     · exact L (i,⟨j.1-1,by omega⟩) (i,⟨j.1+1,by omega⟩) (⟨1,by omega⟩,j) (Or.inl ⟨rfl,Or.inr (by dsimp[A];omega)⟩) (Or.inl ⟨rfl,Or.inl (by dsimp[A];omega)⟩) (Or.inr ⟨rfl,Or.inl (by dsimp[A];omega)⟩) (B (Or.inr (by dsimp;omega))) (B (Or.inl (by dsimp;omega))) (B (Or.inl (by dsimp;omega)))
 · by_cases AG:i.1=m-1
   · by_cases s:j.1=0
     · apply I;have n:=C (De g) _ _ _ _ ((F9 (by omega:1<=m) g _ _ _ _).mpr o) (by rw[R,P]) (by simp only[CB,De]at K ⊢;rw[<-K];congr 1<;>exact Uf (by dsimp[z];try omega))
       rwa[show (⟨3,by omega⟩,⟨3,by omega⟩)=(⟨5+m-(3+i.1),by omega⟩,⟨3+j.1,by omega⟩) from Un (Uf (by dsimp;omega)) (Uf (by dsimp;omega))]at n
     · by_cases AA:j.1=m-1
       · apply J;apply I;have n:=C (De (DN g)) _ _ _ _ ((F9 (by omega:1<=m) _ _ _ _ _).mpr ((Fb (by omega:1<=m) g _ _ _ _).mpr o)) (by rw[R,Q,P]) (by simp only[CB,De,DN]at K ⊢;rw[<-K];congr 1<;>exact Uf (by dsimp[z];try omega))
         rwa[show (⟨3,by omega⟩,⟨3,by omega⟩)=(⟨5+m-(3+i.1),by omega⟩,⟨5+m-(3+j.1),by omega⟩) from Un (Uf (by dsimp;omega)) (Uf (by dsimp;omega))]at n
       · exact L (i,⟨j.1-1,by omega⟩) (i,⟨j.1+1,by omega⟩) (⟨i.1-1,by omega⟩,j) (Or.inl ⟨rfl,Or.inr (by dsimp[A];omega)⟩) (Or.inl ⟨rfl,Or.inl (by dsimp[A];omega)⟩) (Or.inr ⟨rfl,Or.inr (by dsimp[A];omega)⟩) (B (Or.inr (by dsimp;omega))) (B (Or.inl (by dsimp;omega))) (B (Or.inl (by dsimp;omega)))
   · let y:F:=⟨if j.1+1 < m then j.1+1 else j.1-1,by split_ifs<;>omega⟩
     exact L (⟨i.1-1,by omega⟩,j) (⟨i.1+1,by omega⟩,j) (i,y) (Or.inr ⟨rfl,Or.inr (by dsimp[A];omega)⟩) (Or.inr ⟨rfl,Or.inl (by dsimp[A];omega)⟩) (Or.inl ⟨rfl,by dsimp[y,A];split_ifs<;>[left;right]<;>omega⟩) (B (Or.inl (by dsimp;omega))) (B (Or.inl (by dsimp;omega))) (B (Or.inl (by dsimp;omega)))
noncomputable def E2(A B D K:Fin 26->Xj Tet):ℤ:=∑q∈ET 2,DB A B D K 2 q.1.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1
noncomputable def Kc(n:ℕ):ℤ:=E2 (B9 n) (B9 n) (B9 n) (B9 n)
noncomputable def IQ(n:ℕ):ℤ :=
 2*E2 (CR true n) (EP true n) (CR false n) (EP false n)+2*E2 (CR true n) (EP false n) (CR false n) (EP true n) -
 4*E2 (CR true n) (EP true n) (CR true n) (EP false n)+E2 (CR true n) (EP true n) (CR true n) (EP true n)
noncomputable def Qc(n:ℕ):ℤ :=
 E2 (Dw true true n) (B9 n) (CR false n) (CR false n)+E2 (Dw false false n) (B9 n) (CR true n) (CR true n) +
 E2 (Dw true true n) (B9 n) (CR true n) (CR true n)+2*E2 (Dw true false n) (B9 n) (CR false n) (CR true n) -
 2*E2 (Dw true true n) (B9 n) (CR false n) (CR true n)-2*E2 (Dw false true n) (B9 n) (CR true n) (CR true n)
noncomputable def Qd(n:ℕ):ℤ :=
 E2 (DL true n) (B9 n) (CR false n) (B9 n)+E2 (DL false n) (B9 n) (CR true n) (B9 n) -
 E2 (DL true n) (B9 n) (CR true n) (B9 n)+E2 (CR true n) (DU true n) (CR false n) (B9 n) +
 E2 (CR false n) (DU true n) (CR true n) (B9 n)-E2 (CR true n) (DU true n) (CR true n) (B9 n)
noncomputable def J5(n:ℕ):ℤ :=
 8*E2 (EE n) (B9 n) (CR false n) (B9 n)+4*E2 (EB n) (B9 n) (B9 n) (B9 n) +
 4*E2 (B9 n) (B9 n) (DU false n) (B9 n)+4*Qc n+2*IQ n+8*Qd n +
 4*E2 (EA n) (B9 n) (B9 n) (B9 n)+2*E2 (DU true n) (DU true n) (B9 n) (B9 n) +
 4*E2 (DU true n) (B9 n) (DU true n) (B9 n)
lemma Oh : E2 (EE 2) (B9 2) (CR false 2) (CR false 2)=142 /\ IQ 2=0 /\ (∀m,3<=m->Kc m=10*(m:ℤ)^2+36*(m:ℤ)+30) /\ (∀m,3<=m->J5 m=82*(m:ℤ)^3+164*(m:ℤ)^2-194*(m:ℤ)-356):=by
 let Z:=(false,false);let R:=@List.replicate (Bool×Bool);let AT (s:List (Bool×Bool)):Fin 26->Xj Tet:=λ l=>C4 2 (Bx l.1) (Bw l.1) s;let Y:=B9;let C0:=CR false;let CN:=CR true;let M0:=EP false;let MN:=EP true;let IN:=DU true;have Aj:=Og;simp only[PL,Vb,VI]at Aj;rcases Aj with⟨⟨⟨⟨⟨⟨⟨⟨⟨AL,AH⟩,hp2_3⟩,hp2_4⟩,hp2_5⟩,hr3⟩,hr4⟩,hr5⟩,hr6⟩,hr7⟩;let P (F:Fin 26->Xj Tet):=∃L:List (List (Bool×Bool)),(∀s∈L,1<=s.length/\s.length<=9)/\L.length<=6/\∀l,F l=CJ (L.map λ s=>AT s l);have AG (F:Fin 26->Xj Tet) (s:List (Bool×Bool)) (h:1<=s.length/\s.length<=9) (hf:∀l,F l=AT s l):P F:=⟨[s],by simpa,by simp,λ l=>by simp[CJ,Fc,hf l]⟩
 have AY (F:Fin 26->Xj Tet) (k:ℕ) (L:ℕ->List (Bool×Bool)) (hl:∀j < k,1<=(L j).length/\(L j).length<=9) (hk:k<=6) (hf:∀l,F l=CJ ((List.range k).map λ j=>AT (L j) l)):P F :=
  ⟨(List.range k).map L,λ s Q=>by rcases List.mem_map.mp Q with⟨j,hj,rfl⟩;exact hl j (List.mem_range.mp hj),by simpa,λ l=>by rw[hf l,Up];rfl⟩
 have sP n (h:1<=n/\n<=9:=by omega):P (Y n):=AG _ _ (by simp;omega) (Ef n h.1)
 have w b n (h:1<=n/\n<=9:=by omega):P (CR b n):=AG _ _ (by simp;omega) (Fu b n h.1)
 have z b n (h:2<=n/\n<=9:=by omega):P (EP b n):=AG _ _ (by simp;omega) (JS b n h.1)
 have Ai n (h:2<=n/\n<=9:=by omega):P (EE n):=AG _ _ (by simp;omega) (JJ n h.1)
 have AJ a b n (h:2<=n/\n<=9:=by omega):P (Dw a b n):=AG _ _ (by simp;omega) (Lk a b n h.1)
 have Am b n (h:2<=n/\n<=7:=by omega):P (DU b n):=AY _ _ _ (λ j hj=>by simp;omega) (by omega) (Dy b n h.1)
 have A2 n (h:3<=n/\n<=7:=by omega):P (EB n):=AY _ _ _ (λ j hj=>by simp;omega) (by omega) (HQ n h.1)
 have Ag b n (h:3<=n/\n<=7:=by omega):P (DL b n):=AY _ _ _ (λ j hj=>by simp;omega) (by omega) (Fj b n h.1)
 have Az n (h:3<=n/\n<=7:=by omega):P (EA n):=⟨(List.range (n-4)).flatMap λ j2=>(List.range (j2+1)).map λ j1=>R (j1+1) Z++[(true,true)]++R (j2+1-j1) Z++[(true,true)]++R (n-4-j2) Z,
  λ s Q=>by rcases List.mem_flatMap.mp Q with⟨j2,Ay,S⟩;rcases List.mem_map.mp S with⟨j1,A6,rfl⟩;dsimp only[R,Z]at *;simp only[Wy,U5,U6,U7,U8]at Ay A6 ⊢;omega,
  by rw[List.length_flatMap];simp only[U1,U2];rcases (by omega:n=3\/n=4\/n=5\/n=6\/n=7) with rfl | rfl | rfl | rfl | rfl<;>decide,
  λ l=>by dsimp only[R,Z];rw[Hc n h.1 l,XC];apply congrArg CJ;exact XN λ _ _=>by rw[Up];rfl⟩
 have M {A B D K}:P A->P B->P D->P K->RJ ((Jp 2).map (E6 2)) (Dp (BU A)) (Dp (CQ B)) (Dp (BU D)) (Dp (CQ K))=E2 A B D K :=
  λ⟨_,a1,b1,c1⟩ ⟨_,a2,b2,c2⟩ ⟨_,a3,b3,c3⟩ ⟨_,a4,b4,c4⟩=>GZ 2 A B D K _ _ _ _ a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4
 rcases El with⟨_,_,a3,a4,a5,a6,a7,_⟩;rcases GP with⟨_,b2,b3,b4,b5,b6,b7,_⟩;rcases Fi with⟨_,c2,c3,c4,c5,c6,c7⟩;rcases Mb with⟨_,d2,d3,N,d5,d6,d7⟩;rcases GY with⟨_,e2,e3,e4,e5,e6,e7⟩;rcases Mc with⟨_,f2,f3,f4,f5,f6,f7⟩;rcases Qq with⟨⟨g2,g3,g4,g5,g6,g7⟩,⟨S,h3,h4,h5,h6,h7⟩⟩;rcases KV with⟨i2,i3,i4,i5,i6,i7⟩;rcases PW with⟨⟨j3,j4,j5,j6,j7⟩,⟨k3,k4,k5,k6,k7⟩,⟨l3,l4,l5,l6,l7⟩,⟨m3,m4,m5,m6,m7⟩⟩;rcases JL with⟨n3,n4,n5,n6,n7⟩;rcases GQ with⟨o3,o4,o5,o6,o7⟩;rcases Ob with⟨p3,p4,p5,p6,p7⟩;rcases I0 with⟨q3,q4,q5,q6,q7⟩;rcases Go with⟨⟨r3,r4,r5,r6,r7⟩,⟨s3,s4,s5,s6,s7⟩⟩;rcases I1 with⟨t3,t4,t5,t6,t7⟩;have AI:E2 (EE 2) (Y 2) (C0 2) (C0 2)=142:=by have h:=M (Ai 2) (sP 2) (w false 2) (w false 2);rw[i2,b2,c2,d2]at h;rw[<-h,AL]
 have AD:IQ 2=0:=by have u1:=M (w true 2) (z true 2) (w false 2) (z false 2);have u2:=M (w true 2) (z false 2) (w false 2) (z true 2);have u3:=M (w true 2) (z true 2) (w true 2) (z false 2);have u4:=M (w true 2) (z true 2) (w true 2) (z true 2);rw[e2,S,c2,g2]at u1;rw[e2,g2,c2,S]at u2;rw[e2,S,g2]at u3;rw[e2,S]at u4;dsimp only[IQ];rw[<-u1,<-u2,<-u3,<-u4];exact AH
 let Dn m0 (F:ℕ->Fin 26->Xj Tet) d k:=∀n ≥ m0,∀l:Fin 26,∀s<26,∀a b c,a+b+c<=k->DP d (λ t=>(((F t l).get s).get a b c:ℤ)) n=0;let T (m0:ℕ) (F:ℕ->Fin 26->Xj Tet) (d:ℕ->ℕ):=∀l:Fin 26,∀s<26,∀a b c,a+b+c<=2->∀n,m0<=n->DP (d (a+b+c)+1) (λ t=>(((F t l).get s).get a b c:ℤ)) n=0
 have X (m0:ℕ) (F:ℕ->Fin 26->Xj Tet) (k d1 d2:ℕ) (h1:Dn m0 F (d1+1) k) (S:Dn m0 F (d2+1) 2):T m0 F (λ p=>if p<=k then d1 else d2):=
  λ l s Q a b c Av n O=>by dsimp only;split_ifs with h;exact h1 n O l s Q a b c h;exact S n O l s Q a b c Av
 let C (p:ℕ):=if p<=1 then 0 else 1;let E (_:ℕ):=0;let AE (p:ℕ):=if p<=1 then 1 else 2;let U (p:ℕ):=if p<=0 then 0 else 1;let AR (p:ℕ):=if p<=1 then 0 else 2;have AB:T 3 Y C:=X 3 Y 1 0 1 (λ n O=>Fv n (by omega)) GR
 have G:T 4 Y C:=λ l s Q a b c S n O=>AB l s Q a b c S n (by omega)
 have V:T 4 C0 C:=X 4 C0 1 0 1 (λ n O=>Ib n (by omega)) (λ n O=>KW n (by omega))
 have H:T 4 CN E:=λ l s Q a b c S n O=>Ht n (by omega) l s Q a b c S
 have AK:T 4 M0 C:=X 4 M0 1 0 1 (λ n O=>Mf n (by omega)) PH
 have AA:T 4 MN E:=λ l s Q a b c S n O=>Rs n (by omega) l s Q a b c S
 have BD:T 4 EE C:=X 4 EE 1 0 1 PI Rt;have Aw:T 4 (Dw false false) C:=λ l s Q a b c S n O=>by have h:=PJ false false n O l s Q a b c S;dsimp only[C];simp only[Vi,Va,↓reduceIte]at h;split_ifs at h ⊢<;>exact h
 have AZ n0 nm (ht:(n0||nm)=true):T 4 (Dw n0 nm) E:=λ l s Q a b c S n O=>by have h:=PJ n0 nm n O l s Q a b c S;dsimp only[E];simpa only[ht,↓reduceIte] using h
 have A1:T 4 (DU false) AE:=X 4 (DU false) 1 1 2 NK Qs;have u:T 4 IN U:=X 4 IN 0 0 1 (λ n O l s Q a b c h=>LF n O l s Q a b c (by omega)) JN
 have BC:T 4 EB AE:=X 4 EB 1 1 2 Mg QS;have BA:T 4 (DL false) U:=X 4 (DL false) 0 0 1 (λ n O l s Q a b c h=>KX n O l s Q a b c (by omega)) PY
 have Al:T 4 (DL true) C:=X 4 (DL true) 1 0 1 Ll PZ;have Ax:T 4 EA AR:=X 4 EA 1 0 2 Mh QT;refine⟨AI,AD,λ m Ah=>?_,λ m Ah=>?_⟩
 · have hp {n pN qN} {v t:ℤ} (ep:BU (Y n)=pN) (eq:CQ (Y n)=qN) (Q:RJ ((Jp 2).map (E6 2)) (Dp pN) (Dp qN) (Dp pN) (Dp qN)=v) (h:1<=n/\n<=9:=by omega) (ht:v=t:=by norm_num):Kc n=t:=by
    have:=M (sP n h) (sP n h) (sP n h) (sP n h);rw[ep,eq]at this;dsimp only[Kc];rw[<-this,Q,ht]
   exact GF 3 3 Kc (λ n=>10*(n:ℤ)^2+36*(n:ℤ)+30)
    (Gc (sMC:=2) (m0:=3) (D:=2) Y Y Y Y C C C C AB AB AB AB (λ _ _ _ _ _ _=>by dsimp only[C];split_ifs<;>omega)) (λ n _=>Ki 10 36 30 n)
    (λ j hj=>by interval_cases j;exact hp a3 b3 hp2_3;exact hp a4 b4 hp2_4;exact hp a5 b5 hp2_5) m Ah
 · have x:∀n {a b c d e f g h i j k l m' n' o p q r s t},
    BU (Y n)=a->CQ (Y n)=b->BU (C0 n)=c->CQ (C0 n)=d->BU (CN n)=e->CQ (CN n)=f->CQ (M0 n)=g->CQ (MN n)=h ->
    BU (EE n)=i->BU (Dw false false n)=j->BU (Dw true false n)=k->BU (Dw false true n)=l->BU (Dw true true n)=m' ->
    BU (DU false n)=n'->BU (IN n)=o->CQ (IN n)=p->BU (EB n)=q->BU (DL false n)=r->BU (DL true n)=s ->
    BU (EA n)=t->(O:3<=n/\n<=7:=by omega)->Qb ((Jp 2).map (E6 2)) (Dp a) (Dp b) c d e f g h i j k l m' n' o p q r s t=J5 n:=by
    rintro n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl O;have J:=sP n;have W:=w false n;have I:=w true n;have AV:=z false n;have AC:=z true n;have BH:=Ai n;have At:=AJ false false n;have A5:=AJ true false n;have BG:=AJ false true n;have AQ:=AJ true true n;have A4:=Am false n;have y:=Am true n;have A3:=A2 n O;have A8:=Ag false n O;have Ak:=Ag true n O;have A0:=Az n O;dsimp only[Qb,J5,Qc,Qd,IQ,Y,C0,CN,M0,MN,IN];rw[M BH J W J,M A3 J J J,M J J A4 J,M AQ J W W,M At J I I,M AQ J I I,M A5 J W I,M AQ J W I,M BG J I I,M I AC W AV,M I AV W AC,M I AC I AV,M I AC I AC,M Ak J W J,M A8 J I J,M Ak J I J,M I y W J,M W y I J,M I y I J,M A0 J J J,M y y J J,M y J y J]
   have BB (n:ℕ) (O:4<=n):DP 4 J5 n=0:=by
    have N {A B D K:ℕ->Fin 26->Xj Tet} (d1 d2 d3 N:ℕ->ℕ) (h1:T 4 A d1) (S:T 4 B d2) (h3:T 4 D d3) (h4:T 4 K N)
     (hb:∀s s' t t',s+t<=2->s'+t'<=2->d1 s+d2 s'+d3 t+N t'<=3:=by intros;(try dsimp only[C,E,AE,U,AR]);(try split_ifs);all_goals omega):
     DP 4 (λ t=>E2 (A t) (B t) (D t) (K t)) n=0 :=
     Gc (sMC:=2) (m0:=4) (D:=3) A B D K d1 d2 d3 N h1 S h3 h4 hb n O
    have AU:=AZ true true rfl;dsimp only[Y,C0,CN,M0,MN,IN]at G V H AK AA u;unfold J5 Qc Qd IQ
    simp only[K5,Sh,GB,
     N C C C C BD G V G,N AE C C C BC G G G,N C C AE C G G A1 G,
     N E C C C AU G V V,N C C E E Aw G H H,N E C E E AU G H H,
     N E C C E (AZ true false rfl) G V H,N E C C E AU G V H,N E C E E (AZ false true rfl) G H H,
     N E E C C H AA V AK,N E C C E H AK V AA,N E E E C H AA H AK,N E E E E H AA H AA,
     N C C C C Al G V G,N U C E C BA G H G,N C C E C Al G H G,
     N E U C C H u V G,N C U E C V u H G,N E U E C H u H G,
     N AR C C C Ax G G G,N U U C C u u G G,N U C U C u G u G];ring
   by_cases BI:4<=m
   · exact GF 4 4 J5 (λ n=>82*(n:ℤ)^3+164*(n:ℤ)^2-194*(n:ℤ)-356) BB (λ n _=>by simpa[sub_eq_add_neg] using L5 82 164 (-194) (-356) n)
      (λ j hj=>by interval_cases j;(rw[<-x 4 a4 b4 c4 N e4 f4 g4 h4 i4 j4 k4 l4 m4 n4 o4 p4 q4 r4 s4 t4,hr4];norm_num);(rw[<-x 5 a5 b5 c5 d5 e5 f5 g5 h5 i5 j5 k5 l5 m5 n5 o5 p5 q5 r5 s5 t5,hr5];norm_num);(rw[<-x 6 a6 b6 c6 d6 e6 f6 g6 h6 i6 j6 k6 l6 m6 n6 o6 p6 q6 r6 s6 t6,hr6];norm_num);(rw[<-x 7 a7 b7 c7 d7 e7 f7 g7 h7 i7 j7 k7 l7 m7 n7 o7 p7 q7 r7 s7 t7,hr7];norm_num)) m BI
   · have AP:m=3:=by omega
     subst AP;rw[<-x 3 a3 b3 c3 d3 e3 f3 g3 h3 i3 j3 k3 l3 m3 n3 o3 p3 q3 r3 s3 t3,hr3];norm_num
lemma UI(A C D B:Prop) [Decidable A] [Decidable C] [Decidable D] [Decidable B] (c:ℤ) (K:¬(A/\C)) (I:¬(D/\B)) (J:(¬(A\/C)\/¬(D\/B))->c=0): c=(if A/\D then c else 0)+(if A/\B then c else 0)+(if C/\D then c else 0)+(if C/\B then c else 0):=by by_cases F:A<;>by_cases H:C<;>by_cases E:D<;>by_cases G:B<;>simp_all
set_option maxHeartbeats 20000000 in
open Classical in
lemma Lc(m:ℕ) (hm:2<=m): ((univ.filter λ g:Fin (6+m)->Fin (6+m)->Bool => DR m m g/\By (CB g)=2).card:ℤ) = 20*(m:ℤ)^4+54*(m:ℤ)^3-16*(m:ℤ)^2-62*(m:ℤ)+4:=by
 let F:=Fin m;let P:=F×F;let G:=Fin (6+m);let Z:=(false,false);let R:=@List.replicate (Bool×Bool);let J:F:=⟨0,by omega⟩;let U:F:=⟨m-1,by omega⟩;let z0:F->Bool:=λ _=>false
 let rv (x:F):F:=⟨m-1-x.1,by omega⟩;let sh (x:F):G:=⟨3+x.1,by omega⟩
 let Y (k:Fin (m-2)):F:=⟨k.1+1,by omega⟩;let p2 (j:Fin (m-3)):F:=⟨j.1+2,by omega⟩
 let V (j:Fin (m-1)):F:=⟨j.1,by omega⟩;let X (j:Fin (m-1)):F:=⟨j.1+1,by omega⟩
 let N (idx:F) (b:Bool):F->Bool:=λ k=>if k.1=idx.1 then b else false;let AQ (i1 i2:F) (b1 b2:Bool):F->Bool:=λ k=>if k.1=i1.1 then b1 else if k.1=i2.1 then b2 else false;let I:P:=(J,J);let w:P:=(J,U);let AP:P:=(U,J);let o:P:=(U,U);let M (p q:P):F->F->Bool:=λ i j=>decide ((i,j)=p\/(i,j)=q);let C (p q:P):=(univ.filter λ g:G->G->Bool=>CB g=M p q/\DR m m g).card;let Ac (p q:P) (a b c d:F->Bool):=univ.filter λ g:G->G->Bool=>CB g=M p q/\DQ m (by omega) g a b c d
 let AU (g:G->G->Bool) (r:P):=(r.1.1=0/\DY g 2 r.2=true)\/(r.1.1=m-1/\D4 g 0 r.2=true)\/(r.2.1=0/\Dr g r.1 2=true)\/(r.2.1=m-1/\Eg g r.1 0=true);let AO (s:List (Bool×Bool)):Fin 26->Xj Tet:=λ l=>C4 2 (Bx l.1) (Bw l.1) s;let E:=E2;let P_:=B9;let C0:=CR false;let CN:=CR true;let M0:=EP false;let MN:=EP true;let IN:=DU true;let Bk:=Qc;let CP:=Qd;let Cv:=J5;have DI {n} (f:Fin n->Bool×Bool) (h:∀i,f i=Z):List.ofFn f=List.replicate n (false,false):=by rw[<-RI];congr 1;exact funext h
 have AM {f g:F->Bool×Bool} {s} (h:List.ofFn g=s) (e:∀k,f k=g k):List.ofFn f=s:=(congrArg List.ofFn (funext e)).trans h
 have AL {p q:P} {r c:F->F} (h:∀k,¬((r k).1=p.1.1/\(c k).1=p.2.1\/(r k).1=q.1.1/\(c k).1=q.2.1)):
   List.ofFn (λ k=>(M p q (r k) (c k),false))=List.replicate m (false,false):=
   DI _ λ k=>by simp only[M,Z,Um,VE,VG,P,F,Uo,Ue];exact h k
 have AV {p q:P} {r c:F} {Q:Prop} [Decidable Q] (h:((r.1=p.1.1/\c.1=p.2.1)\/(r.1=q.1.1/\c.1=q.2.1))↔Q):
   M p q r c=decide Q:=by simp only[M,VH,P,F,Uo,Ue];exact h
 have AY (p q:P):M p q p.1 p.2=true/\M p q q.1 q.2=true:=⟨by simp[M],by simp[M]⟩
 have Az (p q:P) (AI:p≠q):By (M p q)=2:=by simp only[By];rw[show (∑i:F,∑j:F,(M p q i j).toNat) = ∑r:P,(if r=p\/r=q then 1 else 0) by rw[Vz];exact V3 rfl λ _ _=>V3 rfl λ _ _=>by simp only[M];split_ifs with h<;>simp[h],sum_ite,WL,VU,WG,smul_eq_mul,VW,show univ.filter (λ r:P=>r=p\/r=q) = {p,q} by ext r;simp,WU AI]
 have Af {p q} (AI:p≠q) (a b c d:F->Bool) {s1 s2 s3 s4}
     (e1:List.ofFn (λ k:F=>(M p q J k,a k))=s1) (e2:List.ofFn (λ k:F=>(M p q U k,b k))=s2)
     (e3:List.ofFn (λ k:F=>(M p q k J,c k))=s3) (e4:List.ofFn (λ k:F=>(M p q k U,d k))=s4):
     ((Ac p q a b c d).card:ℤ)=E (AO s1) (AO s2) (AO s3) (AO s4):=by
  have h:=EV (by omega:1<=m) (M p q) a b c d
  dsimp only[Ac,E,E2,AO];rw[h,Az _ _ AI,V3 (show _=ET 2 by ext r;simp[ET]) λ _ _=>rfl]
  simp only[show (⟨0,by omega⟩:F)=J from rfl,show (⟨m-1,by omega⟩:F)=U from rfl];rw[e1,e2,e3,e4]
 have Ai (p q:P) (a b c d:F->Bool):Ac p q a b c d=(Ac p q z0 z0 z0 z0).filter λ g =>
     (∀k,a k=true->DY g 2 k=M p q J k)/\(∀k,b k=true->D4 g 0 k=M p q U k) /\
     (∀i,c i=true->Dr g i 2=M p q i J)/\(∀i,d i=true->Eg g i 0=M p q i U):=by
  ext g;simp only[Ac,V4,V5,VD];simp only[DQ,z0,Va,IsEmpty.forall_iff,implies_true,VD]
  exact⟨λ⟨hM,h1,h2,h3,h4,h5,h6⟩=>⟨⟨hM,h1,h6⟩,by rwa[<-hM],by rwa[<-hM],by rwa[<-hM],by rwa[<-hM]⟩,
   λ⟨⟨hM,h1,h6⟩,h2,h3,h4,h5⟩=>⟨hM,h1,by rwa[hM],by rwa[hM],by rwa[hM],by rwa[hM],h6⟩⟩
 have BP (A B:F->Bool):(∀k:F,z0 k=true->A k=B k)↔True:=by simp[z0]
 have Am (idx:F) (b:Bool) (A B:F->Bool) (hB:B idx=true):(∀k:F,N idx b k=true->A k=B k)↔(b=true->A idx=true):=
  ⟨λ h hb=>by simpa[hB] using h idx (by simp[N,hb]),λ h k hk=>by dsimp[N]at hk;split_ifs at hk with h0;rw[Uf h0];simpa[hB] using h hk⟩
 have CO (i1 i2:F) (AI:i1.1≠i2.1) (b1 b2:Bool) (A B:F->Bool) (h1:B i1=true) (h2:B i2=true):
     (∀k:F,AQ i1 i2 b1 b2 k=true->A k=B k)↔(b1=true->A i1=true)/\(b2=true->A i2=true):=
  ⟨λ h=>⟨λ hb=>by simpa[h1] using h i1 (by simp[AQ,hb]),λ hb=>by simpa[h2] using h i2 (by simp[AQ,AI.symm,hb])⟩,
   λ⟨x1,x2⟩ k hk=>by dsimp[AQ]at hk;split_ifs at hk with e1 e2;rw[Uf e1];simpa[h1] using x1 hk;rw[Uf e2];simpa[h2] using x2 hk⟩
 have Au:AO (List.replicate m (false,false))=P_ m:=funext λ l=>(Ef m (by omega) l).symm
 have A3 (b:Bool):AO ((true,b):: List.replicate (m-1) (false,false))=CR b m:=funext λ l=>(Fu b m (by omega) l).symm
 have Cj (b:Bool):AO (List.replicate (m-1) (false,false)++[(true,b)])=EP b m:=funext λ l=>(JS b m (by omega) l).symm
 have CC:AO ((true,false):: (true,false):: List.replicate (m-2) (false,false))=EE m:=funext λ l=>(JJ m hm l).symm;have CZ (a b:Bool):AO ((true,a):: List.replicate (m-2) (false,false)++[(true,b)])=Dw a b m:=funext λ l=>(Lk a b m hm l).symm
 have BJ:2*(univ.filter λ g:G->G->Bool=>DR m m g/\By (CB g)=2).card = ∑pq∈univ.filter (λ x:P×P=>x.1≠x.2),C pq.1 pq.2:=by
  let GS:=univ.filter λ g:G->G->Bool=>DR m m g/\By (CB g)=2;let PS:=univ.filter λ x:P×P=>x.1≠x.2;rw[V3 rfl λ pq BI=>show C pq.1 pq.2=(GS.filter λ g=>CB g=M pq.1 pq.2).card by rw[mf]at BI;dsimp only[C];congr 1;ext g;simp only[GS,V4,V5,VD];exact⟨λ⟨hM,hv⟩=>⟨⟨hv,hM ▸ Az _ _ BI⟩,hM⟩,λ⟨⟨hv,_⟩,hM⟩=>⟨hM,hv⟩⟩]
  simp_rw[WH];rw[WC]
  have DJ:∀g∈GS,(∑pq∈PS,if CB g=M pq.1 pq.2 then 1 else 0)=2:=λ g hg=>by
   rw[mf]at hg;have C8:(univ.filter λ r:P=>CB g r.1 r.2=true).card=2:=by rw[WH,Vz];convert hg.2 using 1;exact V3 rfl λ i _=>V3 rfl λ j _=>by cases CB g i j<;>rfl
   rcases card_eq_two.mp C8 with⟨pa,pb,B5,Bf⟩
   have Cg (x y:P) (e:({pa,pb}:Finset _) = {x,y}):CB g=M x y:=funext λ i=>funext λ j=>by
    have BZ:(i,j)∈univ.filter (λ r:P=>CB g r.1 r.2=true)↔(i,j)=x\/(i,j)=y:=by rw[Bf,e];simp only[V7,V8]
    rw[mf]at BZ;simp only[M];cases hc:CB g i j
    · simp only[hc,Va,false_iff]at BZ;symm;exact decide_eq_false BZ
    · simp only[hc,true_iff]at BZ;symm;exact decide_eq_true BZ
   have hf:PS.filter (λ pq=>CB g=M pq.1 pq.2) = {(pa,pb),(pb,pa)}:=by
    ext ⟨p,q⟩;simp only[PS,V4,V5,VD,V7,V8,Um];refine⟨λ⟨BI,hM⟩=>?_,λ h=>?_⟩
    · have hp:p∈({pa,pb}:Finset _):=by rw[<-Bf,mf,hM];simp[M]
      have hq:q∈({pa,pb}:Finset _):=by rw[<-Bf,mf,hM];simp[M]
      simp only[V7,V8]at hp hq;rcases hp with rfl | rfl<;>rcases hq with rfl | rfl<;>tauto
    · rcases h with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;exact⟨B5,Cg _ _ rfl⟩;exact⟨B5.symm,Cg _ _ (pair_comm _ _)⟩
   rw[<-WH,hf,WU λ h=>B5 (Prod.mk.inj h).1]
  rw[V3 rfl DJ,WG,smul_eq_mul,WZ,show (∑x:G->G->Bool,if DR m m x/\By (CB x)=2 then 1 else 0)=GS.card from (WH _ _).symm]
 have AW (p q:P) (BI:p≠q) (g:G->G->Bool) (hMC:CB g=M p q):
  DR m m g↔DQ m (by omega) g z0 z0 z0 z0/\(Ce p q\/(AU g p/\AU g q)):=by
  have Aw i j:g (sh i) (sh j)=decide ((i,j)=p\/(i,j)=q):=Vl (Vl hMC i) j
  have B6 (r:P) (hr:r=p\/r=q):(∃s,Ce (sh r.1,sh r.2) s/\g s.1 s.2=true)↔(Ce p q\/AU g r):=by
   refine⟨λ⟨⟨si,sj⟩,An,hsT⟩=>?_,λ h=>?_⟩
   · by_cases CA:3<=si.1/\si.1<3+m/\3<=sj.1/\sj.1<3+m
     · left;let sr:P:=(⟨si.1-3,by omega⟩,⟨sj.1-3,by omega⟩)
       have C2:sr=p\/sr=q:=by have:=Aw sr.1 sr.2;rw[show g (sh sr.1) (sh sr.2)=g si sj by congr 1<;>exact Uf (by dsimp[sr,sh];omega),hsT]at this;simpa using this.symm
       have ha:Ce r sr:=by
        rcases An with⟨hi,hj⟩ | ⟨hj,hi⟩
        · exact Or.inl ⟨Uf (by have:=congrArg Fin.val hi;dsimp[sr,sh]at this ⊢;omega),by dsimp[sr,sh]at hj ⊢;rcases hj with hj | hj<;>[left;right]<;>omega⟩
        · exact Or.inr ⟨Uf (by have:=congrArg Fin.val hj;dsimp[sr,sh]at this ⊢;omega),by dsimp[sr,sh]at hi ⊢;rcases hi with hi | hi<;>[left;right]<;>omega⟩
       rcases hr with rfl | rfl<;>rcases C2 with rfl | rfl;exact (Dt _ ha).elim;exact ha;exact DT ha;exact (Dt _ ha).elim
     · right;have rg {a b:G} (h1:a.1=si.1:=by dsimp;omega) (h2:b.1=sj.1:=by dsimp;omega):g a b=true:=by rwa[Uf h1,Uf h2]
       rcases An with⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩<;>replace h1:=congrArg Fin.val h1<;>dsimp[sh]at h1 h2
       · exact Or.inr <| Or.inr <| Or.inr ⟨by omega,rg⟩
       · exact Or.inr <| Or.inr <| Or.inl ⟨by omega,rg⟩
       · exact Or.inr <| Or.inl ⟨by omega,rg⟩
       · exact Or.inl ⟨by omega,rg⟩
   · rcases h with An | ⟨_,hT⟩ | ⟨_,hT⟩ | ⟨_,hT⟩ | ⟨_,hT⟩
     · have Ci {u v:P} (h:Ce u v):Ce (sh u.1,sh u.2) (sh v.1,sh v.2):=by rcases h with⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩<;>[left;left;right;right]<;>exact⟨Uf (by simp[sh,h1]),by dsimp[sh];omega⟩
       rcases hr with rfl | rfl;exact⟨_,Ci An,by rw[Aw];simp⟩;exact⟨_,Ci (DT An),by rw[Aw];simp⟩
     · exact⟨(⟨2,by omega⟩,_),Or.inr ⟨rfl,by dsimp[sh];omega⟩,hT⟩
     · exact⟨(⟨3+m,by omega⟩,_),Or.inr ⟨rfl,by dsimp[sh];omega⟩,hT⟩
     · exact⟨(_,⟨2,by omega⟩),Or.inl ⟨rfl,by dsimp[sh];omega⟩,hT⟩
     · exact⟨(_,⟨3+m,by omega⟩),Or.inl ⟨rfl,by dsimp[sh];omega⟩,hT⟩
  refine⟨λ⟨hbs,hn⟩=>?_,λ⟨Af,hok⟩=>⟨Af.1,λ s=>?_⟩⟩
  · have Bl:=(B6 p (Or.inl rfl)).mp (let ⟨s,ha,he⟩:=hn (sh p.1,sh p.2);⟨s,ha,he.trans (by rw[Aw];simp)⟩)
    have Bn:=(B6 q (Or.inr rfl)).mp (let ⟨s,ha,he⟩:=hn (sh q.1,sh q.2);⟨s,ha,he.trans (by rw[Aw];simp)⟩)
    exact⟨⟨hbs,by simp[z0],by simp[z0],by simp[z0],by simp[z0],λ s _=>hn s⟩,by rcases Bl with h | h;exact Or.inl h;rcases Bn with h' | h';exact Or.inl h';exact Or.inr ⟨h,h'⟩⟩
  · by_cases CA:3<=s.1.1/\s.1.1<3+m/\3<=s.2.1/\s.2.1<3+m
    · let sr:P:=(⟨s.1.1-3,by omega⟩,⟨s.2.1-3,by omega⟩)
      have CH:s=(sh sr.1,sh sr.2):=Un (Uf (by dsimp[sr,sh];omega)) (Uf (by dsimp[sr,sh];omega))
      by_cases A2:sr=p\/sr=q
      · rcases (B6 sr A2).mpr (by rcases hok with h | ⟨hp,hq⟩;exact Or.inl h;rcases A2 with rfl | rfl;exact Or.inr hp;exact Or.inr hq) with⟨t,ha,ht⟩
        rw[CH];exact⟨t,ha,ht.trans (by rw[Aw];simp[A2])⟩
      · have hF:CB g sr.1 sr.2=false:=by rw[hMC];simp only[M,Prod.mk.eta,VG];exact A2
        rcases Mm hm Af (hMC ▸ Az p q BI) sr.1 sr.2 hF with⟨t,ha,ht⟩;rw[CH];exact⟨t,ha,ht.trans hF.symm⟩
    · exact Af.2.2.2.2.2 s CA
 have Ad {p q:P} (AI:p≠q) (Ae:¬Ce p q):univ.filter (λ g=>CB g=M p q/\DR m m g)=(Ac p q z0 z0 z0 z0).filter λ g=>AU g p/\AU g q:=by ext g;simp only[Ac,V4,V5,VD];exact⟨λ⟨hM,hv⟩=>let ⟨h1,h2⟩:=(AW p q AI g hM).mp hv;⟨⟨hM,h1⟩,h2.resolve_left Ae⟩,λ⟨⟨hM,h1⟩,h2⟩=>⟨hM,(AW p q AI g hM).mpr ⟨h1,Or.inr h2⟩⟩⟩
 have CS (S:Finset (G->G->Bool)) (A0 B0 A1 B1:(G->G->Bool)->Prop) [DecidablePred A0] [DecidablePred B0] [DecidablePred A1] [DecidablePred B1] (f:Bool->Bool->Bool->Bool->ℤ)
  (hf:∀V X b0 b1:Bool,((S.filter λ x=>(V=true->A0 x)/\(X=true->A1 x)/\(b0=true->B0 x)/\(b1=true->B1 x)).card:ℤ)=f V X b0 b1):
  ((S.filter λ x=>(A0 x\/B0 x)/\(A1 x\/B1 x)).card:ℤ)=f true true false false+f true false false true+f false true true false+f false false true true-f true true true false-f true true false true-f true false true true-f false true true true+f true true true true:=by
  simp_rw[<-hf,WH,Vs,Wq,Vr,Vq,<-V6,<-WT,<-V6];exact V3 rfl λ x _=>by by_cases h1:A0 x<;>by_cases h2:B0 x<;>by_cases h3:A1 x<;>by_cases h4:B1 x<;>simp only[h1,h2,h3,h4,Va,We,Wf,VE,VP,or_true,VO,↓reduceIte]<;>rfl
 have CK (S:Finset (G->G->Bool)) (A B K:(G->G->Bool)->Prop) [DecidablePred A] [DecidablePred B] [DecidablePred K] (f:Bool->Bool->ℤ)
  (hf:∀a b:Bool,((S.filter λ x=>(a=true->A x)/\(b=true->B x)/\K x).card:ℤ)=f a b):
  ((S.filter λ x=>(A x\/B x)/\K x).card:ℤ)=f true false+f false true-f true true:=by
  simp_rw[<-hf,WH,Vs,Wq,Vr,Vq,<-V6,<-WT];exact V3 rfl λ x _=>by by_cases h1:A x<;>by_cases h2:B x<;>by_cases h3:K x<;>simp only[h1,h2,h3,Va,We,Wf,VE,VP,or_true,VO,↓reduceIte]<;>rfl
 have BA g:AU g I↔DY g 2 J=true\/Dr g J 2=true:=by simp[AU,I,J,show ¬(0=m-1) by omega]
 have Ca g:AU g w↔DY g 2 U=true\/Eg g J 0=true:=by simp[AU,w,J,U,show ¬(0=m-1) by omega,show ¬(m-1=0) by omega]
 have CW g:AU g o↔D4 g 0 U=true\/Eg g U 0=true:=by simp[AU,o,U,show ¬(m-1=0) by omega]
 have A5:(C I o:ℤ)=IQ m:=by
  have AI:I≠o:=by intro h;have:=congrArg (λ x=>x.1.1) h;dsimp[I,o,J,U]at this;omega
  have Ae:¬Ce I o:=by rintro (⟨h,_⟩ | ⟨h,_⟩)<;>(have:=congrArg Fin.val h;dsimp[I,o,J,U]at this;omega)
  have Ab V X b0 b1:((Ac I o (N J V) (N U X) (N J b0) (N U b1)).card:ℤ)=E (CR V m) (EP X m) (CR b0 m) (EP b1 m):=by
   rw[Af AI (N J V) (N U X) (N J b0) (N U b1)
    (AM (HY V m (by omega)) λ j=>Un (AV (by dsimp +zetaDelta;omega)) (by simp only[N,J,Ug]))
    (AM (Q8 X m (by omega)) λ j=>Un (AV (by dsimp +zetaDelta;omega)) (by simp only[N,U,Ug]))
    (AM (HY b0 m (by omega)) λ i=>Un (AV (by dsimp +zetaDelta;omega)) (by simp only[N,J,Ug]))
    (AM (Q8 b1 m (by omega)) λ i=>Un (AV (by dsimp +zetaDelta;omega)) (by simp only[N,U,Ug])),A3,Cj,A3,Cj]
  have hT V X b0 b1:E (CR b0 m) (EP b1 m) (CR V m) (EP X m)=E (CR V m) (EP X m) (CR b0 m) (EP b1 m):=by
   rw[<-Ab b0 b1 V X,<-Ab V X b0 b1];apply congrArg (Nat.cast (R:=ℤ));have DH:=(FL (by omega:1<=m) (M I o) (N J V) (N U X) (N J b0) (N U b1)).2.2
   rwa[show (λ i j=>M I o j i)=M I o by funext i j;simp only[M,I,o,VH,Um,and_comm]]at DH
  have hR V X b0 b1:E (CR X m) (EP V m) (CR b1 m) (EP b0 m)=E (CR V m) (EP X m) (CR b0 m) (EP b1 m):=by
   rw[<-Ab X V b1 b0,<-Ab V X b0 b1];apply congrArg (Nat.cast (R:=ℤ));have hH:=(FL (by omega:1<=m) (M I o) (N J V) (N U X) (N J b0) (N U b1)).1
   have CM:=(FL (by omega:1<=m) (λ i j=>M I o i (rv j)) (λ j=>N J V (rv j)) (λ j=>N U X (rv j)) (N U b1) (N J b0)).2.1
   rw[hH]at CM;have Cs:(λ i j=>M I o (rv i) (rv j))=M I o:=by funext i j;simp only[M,I,o,J,U,rv,VH,Um,P,F,Ue,Ug,VD,VE];(try dsimp only);have:=i.isLt;have:=j.isLt;omega
   have Cl b:(λ k:F=>N J b (rv k))=N U b:=funext λ k=>by simp only[N,J,U,rv];split_ifs<;>first | rfl | omega
   have Cm b:(λ k:F=>N U b (rv k))=N J b:=funext λ k=>by simp only[N,J,U,rv];split_ifs<;>first | rfl | omega
   dsimp only[Ac];rw[Cs,Cl,Cm,Cl,Cm]at CM;exact CM
  dsimp only[C];rw[Ad AI Ae];simp only[BA,CW];rw[CS _ _ _ _ _ (λ V X b0 b1=>E (CR V m) (EP X m) (CR b0 m) (EP b1 m)) λ V X b0 b1=>by rw[<-Ab V X b0 b1,Ai I o (N J V) (N U X) (N J b0) (N U b1)];apply congrArg (Nat.cast (R:=ℤ));apply congrArg Finset.card;ext g;simp only[V4,Am J _ _ (λ k=>M I o J k) (AY I o).1,Am U _ _ (λ k=>M I o U k) (AY I o).2,Am J _ _ (λ i=>M I o i J) (AY I o).1,Am U _ _ (λ i=>M I o i U) (AY I o).2]]
  have:=hT true true false false;have:=hT true false false true;have:=hT true true true false;have:=hR true true true false;have:=hT true true false true;dsimp only[IQ,E,C0,CN,M0,MN];linarith
 have AT p q:C p q=C q p:=by dsimp only[C];apply congrArg Finset.card;ext g;simp only[mf];rw[show M p q=M q p by funext i j;simp only[M,VH,or_comm]]
 have Aa (p q:P):C (p.1,rv p.2) (q.1,rv q.2)=C p q/\C (rv p.1,p.2) (rv q.1,q.2)=C p q/\C (p.2,p.1) (q.2,q.1)=C p q:=by
  have h:=Jw (M p q)
  rw[show (λ i j:F=>M p q i (rv j))=M (p.1,rv p.2) (q.1,rv q.2) by funext i j;simp only[M,rv,VH,Uo,P,F,Ue,Ug,VD,VE];(try dsimp only);have:=j.isLt;have:=p.2.isLt;have:=q.2.isLt;omega,
   show (λ i j:F=>M p q (rv i) j)=M (rv p.1,p.2) (rv q.1,q.2) by funext i j;simp only[M,rv,VH,Uo,P,F,Ue,Ug,VD,VE];(try dsimp only);have:=i.isLt;have:=p.1.isLt;have:=q.1.isLt;omega,
   show (λ i j:F=>M p q j i)=M (p.2,p.1) (q.2,q.1) by funext i j;simp only[M,VH,Uo,and_comm]]at h;exact h
 rcases Oh with⟨Bg,BY,BK,Bb⟩;by_cases BE:3<=m
 swap
 · have DA:m=2:=by omega
   subst DA
   have Bv:(C ((0:Fin 2),(0:Fin 2)) ((0:Fin 2),(1:Fin 2)):ℤ)=E2 (EE 2) (B9 2) (CR false 2) (CR false 2):=by
    have CE:univ.filter (λ g=>CB g=M (0,0) (0,1)/\DR 2 2 g)=Ac (0,0) (0,1) z0 z0 z0 z0:=by ext g;simp only[Ac,mf];exact⟨λ⟨hM,hv⟩=>⟨hM,((AW (0,0) (0,1) (by decide) g hM).mp hv).1⟩,λ⟨hM,Af⟩=>⟨hM,(AW (0,0) (0,1) (by decide) g hM).mpr ⟨Af,Or.inl (Or.inl ⟨rfl,Or.inl rfl⟩)⟩⟩⟩
    dsimp only[C];rw[CE,Af (by decide:((0:Fin 2),(0:Fin 2))≠(0,1)) z0 z0 z0 z0 (s1:=(true,false):: (true,false):: List.replicate 0 (false,false)) (s2:=List.replicate 2 (false,false)) (s3:=(true,false):: List.replicate 1 (false,false)) (s4:=(true,false):: List.replicate 1 (false,false)) (by rw[Wt,Wt,XR];rfl) (by rw[Wt,Wt,XR];rfl) (by rw[Wt,Wt,XR];rfl) (by rw[Wt,Wt,XR];rfl),CC,Au,A3]
   have CD : ∑pq∈univ.filter (λ x:P×P=>x.1≠x.2),C pq.1 pq.2=8*C (0,0) (0,1)+4*C (0,0) (1,1):=by
    rw[show univ.filter (λ x:P×P=>x.1≠x.2) = {((0,0),(0,1)),((0,1),(0,0)),((1,0),(1,1)),((1,1),(1,0)),((0,0),(1,0)),((1,0),(0,0)),((0,1),(1,1)),((1,1),(0,1)),((0,0),(1,1)),((1,1),(0,0)),((0,1),(1,0)),((1,0),(0,1))} by decide]
    repeat rw[WA (by decide)]
    rw[WB];have v1:=AT (0,1) (0,0);have v2:C (1,0) (1,1)=C (0,0) (0,1):=by simpa[rv] using (Aa (0,0) (0,1)).2.1
    have v3:=(AT (1,1) (1,0)).trans v2;have v4:C (0,0) (1,0)=C (0,0) (0,1):=(Aa (0,0) (0,1)).2.2;have v5:=(AT (1,0) (0,0)).trans v4;have v6:C (0,1) (1,1)=C (0,0) (0,1):=(show C (0,1) (1,1)=C (0,0) (1,0) by simpa[rv] using (Aa (0,0) (1,0)).1).trans v4
    have v7:=(AT (1,1) (0,1)).trans v6;have w1:=AT (1,1) (0,0);have w2:C (0,1) (1,0)=C (0,0) (1,1):=by simpa[rv] using (Aa (0,0) (1,1)).1
    have w3:=(AT (1,0) (0,1)).trans w2;dsimp only;rw[v1,v2,v3,v4,v5,v6,v7,w1,w2,w3];ring
   rw[CD]at BJ;have CG:(2:ℤ)*((univ.filter λ g:Fin (6+2)->Fin (6+2)->Bool=>DR 2 2 g/\By (CB g)=2).card:ℤ)=8*(C (0,0) (0,1):ℤ)+4*(C (0,0) (1,1):ℤ):=by exact_mod_cast BJ
   rw[Bv,Bg,show (C (0,0) (1,1):ℤ)=IQ 2 from A5,BY]at CG;have DO:(20*((2:ℕ):ℤ)^4+54*((2:ℕ):ℤ)^3-16*((2:ℕ):ℤ)^2-62*((2:ℕ):ℤ)+4:ℤ)=568:=by norm_num
   linarith
 have BQ:=BK m BE;have Bj:=Bb m BE
 have A2 (k:ℕ) (f:ℕ->ℤ):((List.range k).map f).sum = ∑j∈range k,f j:=by induction k with | zero=>rfl | succ k ih=>simp only[Ww,XM,Uq,List.map_nil,List.sum_append,Uw,List.sum_nil,VU,sum_range_succ,ih]
 let A9 (k:ℕ) (L:ℕ->List (Bool×Bool)) (Q:Fin 26->Xj Tet):=∀l,Q l=CJ ((List.range k).map λ j=>AO (L j) l);have BT {k:ℕ} (L:ℕ->List (Bool×Bool)) (Q:Fin 26->Xj Tet) (hF:A9 k L Q):Q=λ l=>CJ (((List.range k).map λ j=>AO (L j)).map (· l)):=funext λ l=>by rw[hF l,Up];rfl
 have Av {k:ℕ} (L:ℕ->List (Bool×Bool)) (Q:Fin 26->Xj Tet) (hF:A9 k L Q) (B D K:Fin 26->Xj Tet):(∑j:Fin k,E (AO (L j.1)) B D K)=E Q B D K:=by dsimp only[E,E2];rw[WC];exact V3 rfl λ q _=>by rw[BT L Q hF,Gw,Up,Ul (λ j=>DB (AO (L j)) B D K 2 q.1.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1),<-A2];rfl
 have A8 {k:ℕ} (L:ℕ->List (Bool×Bool)) (Q:Fin 26->Xj Tet) (hF:A9 k L Q) (A D K:Fin 26->Xj Tet):(∑j:Fin k,E A (AO (L j.1)) D K)=E A Q D K:=by dsimp only[E,E2];rw[WC];exact V3 rfl λ q _=>by rw[BT L Q hF,Kv,Up,Ul (λ j=>DB A (AO (L j)) D K 2 q.1.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1),<-A2];rfl
 have Bu {k:ℕ} (L:ℕ->List (Bool×Bool)) (Q:Fin 26->Xj Tet) (hF:A9 k L Q) (A B K:Fin 26->Xj Tet):(∑j:Fin k,E A B (AO (L j.1)) K)=E A B Q K:=by dsimp only[E,E2];rw[WC];exact V3 rfl λ q _=>by rw[BT L Q hF,Kw,Up,Ul (λ j=>DB A B (AO (L j)) K 2 q.1.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1),<-A2];rfl
 let FP:=P_ m;let BF:=C0 m;let A6:=CN m;let Ap:=IN m;let AB (p:P):=(p.1.1=0\/p.1.1=m-1)/\(p.2.1=0\/p.2.1=m-1);let W (p:P):=((p.1.1=0\/p.1.1=m-1)/\0 < p.2.1/\p.2.1 < m-1)\/((p.2.1=0\/p.2.1=m-1)/\0 < p.1.1/\p.1.1 < m-1);let Ao (Q:P×P->Prop):ℤ:=∑pq∈univ.filter (λ x:P×P=>x.1≠x.2/\¬Ce x.1 x.2/\Q x),(C pq.1 pq.2:ℤ);have BS {Q:P×P->Prop} [DecidablePred Q]:Ao Q = ∑pq∈univ.filter (λ x:P×P=>x.1≠x.2/\¬Ce x.1 x.2/\Q x),(C pq.1 pq.2:ℤ):=V3 (by ext x;simp only[mf]) λ _ _=>rfl
 have Bp (x y:P):Ce (x.1,rv x.2) (y.1,rv y.2)↔Ce x y:=by constructor<;>(rintro (⟨h1,h2 | h2⟩ | ⟨h1,h2⟩)<;>[exact Or.inl ⟨h1,by dsimp[rv]at h2 ⊢;omega⟩;exact Or.inl ⟨h1,by dsimp[rv]at h2 ⊢;omega⟩;exact Or.inr ⟨Uf (by simp[rv,P,F,Ue,Ug,VD,VE]at h1 ⊢;omega),h2⟩])
 have Bm (x y:P):Ce (rv x.1,x.2) (rv y.1,y.2)↔Ce x y:=by constructor<;>(rintro (⟨h1,h2⟩ | ⟨h1,h2 | h2⟩)<;>[exact Or.inl ⟨Uf (by simp[rv,P,F,Ue,Ug,VD,VE]at h1 ⊢;omega),h2⟩;exact Or.inr ⟨h1,by dsimp[rv]at h2 ⊢;omega⟩;exact Or.inr ⟨h1,by dsimp[rv]at h2 ⊢;omega⟩])
 have Bd:(∑pq∈univ.filter (λ x:P×P=>x.1≠x.2/\Ce x.1 x.2),(C pq.1 pq.2:ℤ)) =
  4*((m:ℤ)-2)*((m:ℤ)-3)*Kc m+16*E (EE m) FP BF FP+8*E (EB m) FP FP FP+8*E FP FP (DU false m) FP:=by
  have Cd:(∑pq∈univ.filter (λ x:P×P=>x.1≠x.2/\Ce x.1 x.2),(C pq.1 pq.2:ℤ))=4 * ∑i:F,∑j:Fin (m-1),(C (i,V j) (i,X j):ℤ):=by
   let fn:Fin 4×F×Fin (m-1)->P×P | (s,i,j)=>match s.1 with | 0=>((i,V j),(i,X j)) | 1=>((i,X j),(i,V j)) | 2=>((V j,i),(X j,i)) | _=>((X j,i),(V j,i))
   have hb:(∑t:Fin 4×F×Fin (m-1),(C (fn t).1 (fn t).2:ℤ)) = ∑pq∈univ.filter (λ x:P×P=>x.1≠x.2/\Ce x.1 x.2),(C pq.1 pq.2:ℤ):=WE (λ t _=>fn t)
    (λ⟨⟨s,hs⟩,i,j⟩ _=>by rw[mf];interval_cases s<;>exact⟨by simp only[fn,V,X,ne_eq,Um,P,F,Ue,Ug,VD,VE];omega,by simp[fn,Ce,V,X]⟩)
    (λ⟨⟨s,hs⟩,i,j⟩ _ ⟨⟨s',hs'⟩,i',j'⟩ _ h=>by interval_cases s<;>interval_cases s'<;>(dsimp only[fn,V,X]at h;(try dsimp only at h);simp only[Um,P,F,Ue,Ug,VD,VE]at h;first | omega | exact Un rfl (Un (Uf (by dsimp only;omega)) (Uf (by dsimp only;omega)))))
    (λ⟨⟨i1,j1⟩,⟨i2,j2⟩⟩ h=>by
     rw[mf]at h;dsimp only[Ce]at h;have:=i1.isLt;have:=j1.isLt;have:=i2.isLt;have:=j2.isLt;rcases h.2 with⟨hi,hj | hj⟩ | ⟨hj,hi | hi⟩
     · exact⟨(0,i1,⟨j1.1,by omega⟩),V5 _,by have:=congrArg Fin.val hi;exact Un (Un rfl (Uf rfl)) (Un (Uf this) (Uf (by dsimp[fn,X];omega)))⟩
     · exact⟨(1,i1,⟨j2.1,by omega⟩),V5 _,by have:=congrArg Fin.val hi;exact Un (Un rfl (Uf (by dsimp[fn,X];omega))) (Un (Uf this) (Uf rfl))⟩
     · exact⟨(2,j1,⟨i1.1,by omega⟩),V5 _,by have:=congrArg Fin.val hj;exact Un (Un (Uf rfl) rfl) (Un (Uf (by dsimp[fn,X];omega)) (Uf this))⟩
     · exact⟨(3,j1,⟨i2.1,by omega⟩),V5 _,by have:=congrArg Fin.val hj;exact Un (Un (Uf (by dsimp[fn,X];omega)) rfl) (Un (Uf rfl) (Uf this))⟩) (λ _ _=>rfl)
   rw[<-hb,Vz,Fin.sum_univ_four];simp only[Vz,fn,Uh,Ui,Uj,show (3:Fin 4).1=3 from rfl]
   rw[show (∑i:F,∑j:Fin (m-1),(C (i,X j) (i,V j):ℤ)) = ∑i:F,∑j:Fin (m-1),(C (i,V j) (i,X j):ℤ) from V3 rfl λ i _=>V3 rfl λ j _=>by exact_mod_cast AT _ _,
       show (∑i:F,∑j:Fin (m-1),(C (V j,i) (X j,i):ℤ)) = ∑i:F,∑j:Fin (m-1),(C (i,V j) (i,X j):ℤ) from V3 rfl λ i _=>V3 rfl λ j _=>by exact_mod_cast (Aa (i,V j) (i,X j)).2.2,
       show (∑i:F,∑j:Fin (m-1),(C (X j,i) (V j,i):ℤ)) = ∑i:F,∑j:Fin (m-1),(C (i,V j) (i,X j):ℤ) from V3 rfl λ i _=>V3 rfl λ j _=>by exact_mod_cast (AT _ _).trans (Aa (i,V j) (i,X j)).2.2];ring
  rw[Cd]
  have CU {k:ℕ} (k2:ℕ) (hk:2<=k) (hk2:k2=k-2) (f:Fin k->ℤ):(∑i:Fin k,f i)=f ⟨0,by omega⟩+f ⟨k-1,by omega⟩ + ∑j:Fin k2,f ⟨j.1+1,by omega⟩:=by
   subst hk2
   have hs:(univ:Finset (Fin k))=insert ⟨0,by omega⟩ (insert ⟨k-1,by omega⟩ (univ.image λ j:Fin (k-2)=>(⟨j.1+1,by omega⟩:Fin k))):=by ext i;simp only[V5,V7,WQ,VD,true_iff];by_cases h0:i.1=0;exact Or.inl (Uf h0);by_cases C9:i.1=k-1;exact Or.inr (Or.inl (Uf C9));exact Or.inr (Or.inr ⟨⟨i.1-1,by omega⟩,Uf (by dsimp;omega)⟩)
   rw[hs,WA (by simp[P,F,Ue,Ug,VD,VE];(try dsimp only);try omega),WA (by simp[P,F,Ue,Ug,VD,VE];(try dsimp only);try omega),sum_image (λ _ _ _ _ h=>Uf (by simp[P,F,Ue,Ug,VD,VE]at h;omega))];ring
  have An (i:F) (j:Fin (m-1)) {s1 s2 s3 s4}
   (e1:List.ofFn (λ k:F=>(M (i,V j) (i,X j) J k,false))=s1) (e2:List.ofFn (λ k:F=>(M (i,V j) (i,X j) U k,false))=s2)
   (e3:List.ofFn (λ k:F=>(M (i,V j) (i,X j) k J,false))=s3) (e4:List.ofFn (λ k:F=>(M (i,V j) (i,X j) k U,false))=s4):
   (C (i,V j) (i,X j):ℤ)=E (AO s1) (AO s2) (AO s3) (AO s4):=by
   have AI:(i,V j)≠(i,X j):=by intro h;simp[V,X,P,F,Ue,Ug,VD,VE]at h
   have CE:univ.filter (λ g=>CB g=M (i,V j) (i,X j)/\DR m m g)=Ac (i,V j) (i,X j) z0 z0 z0 z0:=by ext g;simp only[Ac,mf];exact⟨λ⟨hM,hv⟩=>⟨hM,((AW _ _ AI g hM).mp hv).1⟩,λ⟨hM,Af⟩=>⟨hM,(AW _ _ AI g hM).mpr ⟨Af,Or.inl (Or.inl ⟨rfl,Or.inl rfl⟩)⟩⟩⟩
   dsimp only[C];rw[CE];exact Af AI z0 z0 z0 z0 e1 e2 e3 e4
  have Ba:(C (J,V ⟨0,by omega⟩) (J,X ⟨0,by omega⟩):ℤ)=E (EE m) FP BF FP:=by
   rw[An J ⟨0,by omega⟩
    (AM (SE m hm) λ k=>Un (AV (by dsimp +zetaDelta;omega)) rfl)
    (AL λ _=>by dsimp +zetaDelta;omega)
    (AM (HY false m (by omega)) λ k=>Un (AV (by dsimp +zetaDelta;omega)) (by split_ifs<;>rfl))
    (AL λ _=>by dsimp +zetaDelta;omega),CC,Au,A3]
  have BO (j:Fin (m-3)):j.1+1 < m-1:=by have:=j.isLt;omega
  have BV:(∑j:Fin (m-3),(C (J,V ⟨j.1+1,BO j⟩) (J,X ⟨j.1+1,BO j⟩):ℤ))=E (EB m) FP FP FP:=by
   rw[<-Av _ _ (HQ m BE)];exact V3 rfl λ j _=>by
    rw[An J ⟨j.1+1,BO j⟩
     (AM (Qu m j.1 j.isLt) λ k=>Un (AV (by dsimp +zetaDelta;omega)) rfl)
     (AL λ _=>by dsimp +zetaDelta;omega)
     (AL λ _=>by dsimp +zetaDelta;omega)
     (AL λ _=>by dsimp +zetaDelta;omega),Au]
  have BN:(∑i:Fin (m-2),(C (Y i,V ⟨0,by omega⟩) (Y i,X ⟨0,by omega⟩):ℤ))=E FP FP (DU false m) FP:=by
   rw[<-Bu _ _ (Dy false m hm)];exact V3 rfl λ i _=>by
    rw[An (Y i) ⟨0,by omega⟩
     (AL λ _=>by dsimp +zetaDelta;omega)
     (AL λ _=>by dsimp +zetaDelta;omega)
     (AM (Hv false m i.1 i.isLt) λ k=>Un (AV (by dsimp +zetaDelta;omega)) (by split_ifs<;>rfl))
     (AL λ _=>by dsimp +zetaDelta;omega),Au]
  have BM (i:Fin (m-2)) (j:Fin (m-3)):(C (Y i,V ⟨j.1+1,BO j⟩) (Y i,X ⟨j.1+1,BO j⟩):ℤ)=Kc m:=by
   rw[An (Y i) ⟨j.1+1,BO j⟩
    (AL λ _=>by dsimp +zetaDelta;omega)
    (AL λ _=>by dsimp +zetaDelta;omega)
    (AL λ _=>by dsimp +zetaDelta;omega)
    (AL λ _=>by dsimp +zetaDelta;omega),Au];rfl
  have Br (j:Fin (m-1)):C (U,V j) (U,X j)=C (J,V j) (J,X j):=by simpa[J,U,rv] using (Aa (J,V j) (J,X j)).2.1
  have Bt (i:F):C (i,V ⟨m-1-1,by omega⟩) (i,X ⟨m-1-1,by omega⟩)=C (i,V ⟨0,by omega⟩) (i,X ⟨0,by omega⟩):=by have h:=(Aa (i,V ⟨0,by omega⟩) (i,X ⟨0,by omega⟩)).1;rw[AT]at h;convert h using 2<;>(ext<;>dsimp[V,X,rv]<;>omega)
  rw[CU (m-2) hm rfl];simp_rw[CU (m-3) (by omega:2<=m-1) (by omega)]
  change 4*_=_;simp only[J,U,Y]at Br Bt Ba BV BN BM ⊢;simp only[Br,Bt,Ba,BV,V6,BN,BM,WG,card_univ,V1,nsmul_eq_mul,show ((m-2:ℕ):ℤ)=(m:ℤ)-2 by omega,show ((m-3:ℕ):ℤ)=(m:ℤ)-3 by omega];ring
 have DC:Ao (λ x=>AB x.1/\AB x.2)=8*Bk m+4*IQ m:=by
  rw[BS]
  have B7:univ.filter (λ x:P×P=>x.1≠x.2/\¬Ce x.1 x.2/\AB x.1/\AB x.2) =
   {(I,w),(w,I),(AP,o),(o,AP),(I,AP),(AP,I),(w,o),(o,w),(I,o),(o,I),(w,AP),(AP,w)}:=by
   ext ⟨⟨Y,p2⟩,⟨q1,q2⟩⟩;simp only[mf,V7,V8,Um,AB,I,w,AP,o,J,U,P,F,Ue,Ug,VD,VE];refine⟨by rintro⟨AI,_,⟨Bl | Bl,Ck | Ck⟩,⟨Bn | Bn,hq2 | hq2⟩⟩<;>(simp only[Bl,Ck,Bn,hq2,show ¬(m-1=0) by omega,show ¬(0=m-1) by omega,VD,VE,VQ,VP,or_true,true_or,VO,false_or,VR,or_self];try exact AI (by rw[Um,Ue,Ue];omega)),λ h=>?_⟩
   rcases h with h | h | h | h | h | h | h | h | h | h | h | h<;>rcases h with⟨⟨_,_⟩,⟨_,_⟩⟩
   all_goals exact⟨by intro h;simp only[Um,P,F,Ue]at h;omega,by dsimp only[Ce];rintro (⟨h,h' | h'⟩ | ⟨h,h' | h'⟩)<;>(have:=congrArg Fin.val h;omega),by omega,by omega⟩
  rw[B7];repeat rw[WA (by simp only[V7,V8,I,w,AP,o,J,U,Um,P,F,Ue,Ug,VD,VE,show ¬(0=m-1) by omega,show ¬(m-1=0) by omega,VP,VQ,or_self,VF])]
  rw[WB];have s2:C AP o=C I w:=by simpa[I,w,AP,o,J,U,rv] using (Aa I w).2.1
  have s4:C I AP=C I w:=(Aa I w).2.2;have s6:C w o=C I w:=(show C w o=C I AP by simpa[I,w,AP,o,J,U,rv] using (Aa I AP).1).trans s4
  have d2:C w AP=C I o:=by simpa[I,w,AP,o,J,U,rv] using (Aa I o).1
  have Be:(C I w:ℤ)=Bk m:=by
   have Bs:I≠w:=by intro h;simp only[I,w,J,U,Um,P,F,Ue,Ug]at h;omega
   have Cc:¬Ce I w:=by rintro (⟨_,h | h⟩ | ⟨h,_⟩)<;>(simp only[I,w,J,U,Ue,Ug]at h<;>omega)
   have Ab V X b0 b1:((Ac I w (AQ J U V X) z0 (N J b0) (N J b1)).card:ℤ)=E (Dw V X m) FP (CR b0 m) (CR b1 m):=by
    rw[Af Bs (AQ J U V X) z0 (N J b0) (N J b1)
     (AM (R2 V X m hm) λ j=>Un (AV (by dsimp +zetaDelta;omega)) (by simp only[AQ,J,U,Ug]))
     (AL λ _=>by dsimp +zetaDelta;omega)
     (AM (HY b0 m (by omega)) λ i=>Un (AV (by dsimp +zetaDelta;omega)) (by simp only[N,J,Ug]))
     (AM (HY b1 m (by omega)) λ i=>Un (AV (by dsimp +zetaDelta;omega)) (by simp only[N,J,Ug])),CZ,Au,A3,A3]
   have hH V X b0 b1:E (Dw X V m) FP (CR b1 m) (CR b0 m)=E (Dw V X m) FP (CR b0 m) (CR b1 m):=by
    rw[<-Ab X V b1 b0,<-Ab V X b0 b1];apply congrArg (Nat.cast (R:=ℤ));have h1:=(FL (by omega:1<=m) (M I w) (AQ J U V X) z0 (N J b0) (N J b1)).1
    have Cy:(λ i j=>M I w i (rv j))=M I w:=by funext i j;simp only[M,I,w,J,U,rv,VH,Um,P,F,Ue,Ug,VD,VE];(try dsimp only);have:=j.isLt;omega
    have Co:(λ j:F=>AQ J U V X (rv j))=AQ J U X V:=funext λ j=>by simp only[AQ,J,U,rv];split_ifs<;>first | rfl | omega
    dsimp only[Ac];rw[Cy,Co]at h1;exact h1
   dsimp only[C];rw[Ad Bs Cc];simp only[BA,Ca];rw[CS _ _ _ _ _ (λ V X b0 b1=>E (Dw V X m) FP (CR b0 m) (CR b1 m)) λ V X b0 b1=>by rw[<-Ab V X b0 b1,Ai I w (AQ J U V X) z0 (N J b0) (N J b1)];apply congrArg (Nat.cast (R:=ℤ));apply congrArg Finset.card;ext g;simp only[V4,BP,CO J U (by dsimp[J,U];omega) _ _ _ (λ k=>M I w J k) (AY I w).1 (AY I w).2,Am J _ _ (λ i=>M I w i J) (AY I w).1,Am J _ _ (λ i=>M I w i U) (AY I w).2,VD,VN]]
   have:=hH true false false true;have:=hH true true false true;have:=hH false true true true;dsimp only[Bk,Qc,E,FP,P_,C0,CN];linarith
  rw[AT w I,AT o AP,AT AP I,AT o w,AT o I,AT AP w,s2,s4,s6,d2,Be,A5];ring
 have DK:2*Ao (λ x=>AB x.1/\W x.2)=16*CP m:=by
  rw[BS];let AS (c:P):ℤ:=∑q∈univ.filter (λ q:P=>c≠q/\¬Ce c q/\W q),(C c q:ℤ)
  have Cu:(∑pq∈univ.filter (λ x:P×P=>x.1≠x.2/\¬Ce x.1 x.2/\AB x.1/\W x.2),(C pq.1 pq.2:ℤ))=AS I+AS w+AS AP+AS o:=by
   have h1:(∑pq∈univ.filter (λ x:P×P=>x.1≠x.2/\¬Ce x.1 x.2/\AB x.1/\W x.2),(C pq.1 pq.2:ℤ)) = ∑p∈({I,w,AP,o}:Finset P),AS p:=by
    dsimp only[AS];rw[sum_sigma'];exact WE (λ pq _=>⟨pq.1,pq.2⟩)
     (λ⟨_,_⟩ h=>by simp only[mf,WS,V7,V8,AB,I,w,AP,o,J,U,Uo,P,F,Ue,Ug,VD,VE]at h ⊢;(try dsimp only at h ⊢);exact⟨by rcases h.2.2.1 with⟨h1 | h1,h2 | h2⟩<;>omega,h.1,h.2.1,h.2.2.2⟩)
     (λ⟨_,_⟩ _ ⟨_,_⟩ _ h=>by simp at h;exact Un h.1 h.2)
     (λ⟨p,q⟩ h=>⟨(p,q),by simp only[WS,V7,V8,mf,AB,I,w,AP,o,J,U]at h ⊢;exact⟨h.2.1,h.2.2.1,by rcases h.1 with rfl | rfl | rfl | rfl<;>simp,h.2.2.2⟩,rfl⟩) (λ _ _=>rfl)
   rw[h1];repeat rw[WA (by simp only[V7,V8,I,w,AP,o,J,U,Um,P,F,Ue,Ug,VD,VE,show ¬(0=m-1) by omega,show ¬(m-1=0) by omega,VP,VQ,or_self,VF])]
   rw[WB];ring
  have A4:AS w=AS I/\AS AP=AS I/\AS o=AS I:=by
   have CI (T:P->P) (hi:∀x,T (T x)=x) (ha:∀x y,Ce (T x) (T y)↔Ce x y) (he:∀x,W (T x)↔W x) (hc:∀c q,C (T c) (T q)=C c q) c:AS (T c)=AS c :=
    WE (λ q _=>T q) (λ q hq=>by simp only[mf]at hq ⊢;exact⟨λ e=>hq.1 (by rw[<-hi q,<-e]),λ h=>hq.2.1 (by have h':=(ha c (T q)).mpr h;rwa[hi q]at h'),(he q).mpr hq.2.2⟩) (λ a _ b _ h=>by rw[<-hi a,<-hi b,h]) (λ q hq=>⟨T q,by simp only[mf]at hq ⊢;exact⟨λ e=>hq.1 (by rw[<-hi c,<-hi q,e]),λ h=>hq.2.1 ((ha c q).mp h),(he q).mpr hq.2.2⟩,hi q⟩) (λ q _=>by have h':=hc c (T q);rw[hi q]at h';exact_mod_cast h')
   have hH:=CI (λ q=>(q.1,rv q.2)) (λ⟨_,_⟩=>Un rfl (Uf (by dsimp[rv];omega))) Bp (λ x=>by simp only[W,rv,Ug];have:=x.1.isLt;have:=x.2.isLt;omega) (λ c q=>(Aa c q).1)
   have hV:=CI (λ q=>(rv q.1,q.2)) (λ⟨_,_⟩=>Un (Uf (by dsimp[rv];omega)) rfl) Bm (λ x=>by simp only[W,rv,Ug];have:=x.1.isLt;have:=x.2.isLt;omega) (λ c q=>(Aa c q).2.1)
   have Ch:AS w=AS I:=by simpa[I,w,J,U,rv] using hH I
   exact⟨Ch,by simpa[I,AP,J,U,rv] using hV I,by simpa[w,o,J,U,rv,Ch] using hV w⟩
  have Cx:AS I=2*(∑j:Fin (m-3),(C I (J,p2 j):ℤ))+2*(∑j:Fin (m-2),(C I (U,Y j):ℤ)):=by
   let fn (x:(Fin 2×Fin (m-3)) ⊕ (Fin 2×Fin (m-2))):P:=match x with | .inl (s,j)=>if s.1=0 then (J,p2 j) else (p2 j,J) | .inr (s,j)=>if s.1=0 then (U,Y j) else (Y j,U)
   have hb:(∑x:(Fin 2×Fin (m-3)) ⊕ (Fin 2×Fin (m-2)),(C I (fn x):ℤ))=AS I:=WE (λ x _=>fn x)
    (λ x _=>by rcases x with⟨⟨s,hs⟩,j⟩ | ⟨⟨s,hs⟩,j⟩<;>interval_cases s<;>(rw[mf];exact⟨by simp only[fn,I,J,U,Y,p2,one_ne_zero,↓reduceIte,ne_eq,Um,P,F,Ue,Ug,VD,VE];omega,by rintro (⟨h,h' | h'⟩ | ⟨h,h' | h'⟩)<;>simp only[fn,I,J,U,Y,p2,one_ne_zero,↓reduceIte,Um,P,F,Ue,Ug]at h h'<;>omega,by simp[fn,W,J,U,Y,p2,one_ne_zero];omega⟩))
    (λ x _ y _ h=>by rcases x with⟨⟨s,hs⟩,j⟩ | ⟨⟨s,hs⟩,j⟩<;>rcases y with⟨⟨t,ht⟩,k⟩ | ⟨⟨t,ht⟩,k⟩<;>interval_cases s<;>interval_cases t<;>(simp only[fn,J,U,Y,p2,one_ne_zero,↓reduceIte,Um,P,F,Ue,Ug,VD,VE]at h;first | omega | (simp only[Sum.inl.injEq,Sum.inr.injEq,Um,Ue,Ug,VD];omega)))
    (λ⟨qi,qj⟩ h=>by
     rw[mf]at h;dsimp only[W]at h;have:=qi.isLt;have:=qj.isLt;rcases h.2.2 with⟨h1 | h1,h2,h3⟩ | ⟨h1 | h1,h2,h3⟩
     · have:2<=qj.1:=by by_contra hlt;exact h.2.1 (Or.inl ⟨Uf (by dsimp[I,J];omega),Or.inl (by dsimp[I,J];omega)⟩)
       exact⟨.inl (0,⟨qj.1-2,by omega⟩),V5 _,by ext<;>simp[fn,J,p2]<;>omega⟩
     · exact⟨.inr (0,⟨qj.1-1,by omega⟩),V5 _,by ext<;>simp[fn,U,Y]<;>omega⟩
     · have:2<=qi.1:=by by_contra hlt;exact h.2.1 (Or.inr ⟨Uf (by dsimp[I,J];omega),Or.inl (by dsimp[I,J];omega)⟩)
       exact⟨.inl (1,⟨qi.1-2,by omega⟩),V5 _,by ext<;>simp[fn,J,p2]<;>omega⟩
     · exact⟨.inr (1,⟨qi.1-1,by omega⟩),V5 _,by ext<;>simp[fn,U,Y]<;>omega⟩) (λ _ _=>rfl)
   rw[<-hb,Fintype.sum_sum_type,Vz,Vz,Fin.sum_univ_two,Fin.sum_univ_two];simp only[fn,Uh,Ui,Fin.isValue,one_ne_zero,↓reduceIte,show ∀j,C I (p2 j,J)=C I (J,p2 j) from λ j=>(Aa I (J,p2 j)).2.2,show ∀j,C I (Y j,U)=C I (U,Y j) from λ j=>(Aa I (U,Y j)).2.2];ring
  have Ct:(∑j:Fin (m-3),(C I (J,p2 j):ℤ))=E (DL true m) FP BF FP+E (DL false m) FP A6 FP-E (DL true m) FP A6 FP:=by
   rw[<-Av _ _ (Fj true m BE),<-Av _ _ (Fj false m BE),<-Av _ _ (Fj true m BE),<-V6,<-WT];refine V3 rfl λ j _=>?_;let qj:P:=(J,p2 j);have AI:I≠qj:=by intro h;simp only[I,qj,J,p2,Um,P,F,Ue,Ug]at h;omega
   have Ae:¬Ce I qj:=by dsimp only[Ce,I,qj];rintro (⟨_,h | h⟩ | ⟨h,_⟩)<;>(simp only[J,p2,P,F,Ue,Ug]at h;omega)
   have Bc g:AU g qj↔DY g 2 (p2 j)=true:=by simp[AU,qj,J,p2,show ¬(0=m-1) by omega,show ¬(j.1+2=0) by omega,show ¬(j.1+2=m-1) by omega]
   dsimp only[C];rw[Ad AI Ae];simp only[BA,Bc]
   exact CK _ _ _ _ (λ V b0=>E (AO ((true,V):: List.replicate (j.1+1) (false,false)++[(true,true)]++List.replicate (m-3-j.1) (false,false))) FP (CR b0 m) FP) λ V b0=>by
    dsimp only[FP];rw[<-Au,<-A3,<-Af AI (AQ J (p2 j) V true) z0 (N J b0) z0
     (AM (Qv V m j.1 j.isLt) λ k=>Un (AV (by dsimp +zetaDelta;omega)) (by simp only[AQ,J,p2,Ug]))
     (AL λ _=>by dsimp +zetaDelta;omega)
     (AM (HY b0 m (by omega)) λ i=>Un (AV (by dsimp +zetaDelta;omega)) (by simp only[N,J,Ug]))
     (AL λ _=>by dsimp +zetaDelta;omega),Ai I qj (AQ J (p2 j) V true) z0 (N J b0) z0]
    apply congrArg (Nat.cast (R:=ℤ));apply congrArg Finset.card;ext g;simp only[V4,BP,CO J (p2 j) (by dsimp[J,p2];omega) _ _ _ (λ k=>M I qj J k) (AY I qj).1 (AY I qj).2,Am J _ _ (λ i=>M I qj i J) (AY I qj).1,We,VD,VE];tauto
  have C3:(∑j:Fin (m-2),(C I (U,Y j):ℤ))=E A6 Ap BF FP+E BF Ap A6 FP-E A6 Ap A6 FP:=by
   rw[<-A8 _ _ (Dy true m hm),<-A8 _ _ (Dy true m hm),<-A8 _ _ (Dy true m hm),<-V6,<-WT];refine V3 rfl λ j _=>?_;let qj:P:=(U,Y j);have AI:I≠qj:=by intro h;simp only[I,qj,J,U,Um,P,F,Ue,Ug]at h;omega
   have Ae:¬Ce I qj:=by dsimp only[Ce,I,qj];rintro (⟨h,_⟩ | ⟨h,_⟩)<;>(simp only[J,U,Y,P,F,Ue,Ug]at h;omega)
   have Bc g:AU g qj↔D4 g 0 (Y j)=true:=by simp[AU,qj,U,Y,show ¬(m-1=0) by omega,show ¬(j.1+1=0) by omega,show ¬(j.1+1=m-1) by omega]
   dsimp only[C];rw[Ad AI Ae];simp only[BA,Bc]
   exact CK _ _ _ _ (λ V b0=>E (CR V m) (AO (List.replicate (j.1+1) (false,false)++[(true,true)]++List.replicate (m-2-j.1) (false,false))) (CR b0 m) FP) λ V b0=>by
    dsimp only[FP];rw[<-Au,<-A3,<-A3,<-Af AI (N J V) (N (Y j) true) (N J b0) z0
     (AM (HY V m (by omega)) λ k=>Un (AV (by dsimp +zetaDelta;omega)) (by simp only[N,J,Ug]))
     (AM (Hv true m j.1 j.isLt) λ k=>Un (AV (by dsimp +zetaDelta;omega)) (by simp only[N,Y,Ug]))
     (AM (HY b0 m (by omega)) λ i=>Un (AV (by dsimp +zetaDelta;omega)) (by simp only[N,J,Ug]))
     (AL λ _=>by dsimp +zetaDelta;omega),Ai I qj (N J V) (N (Y j) true) (N J b0) z0]
    apply congrArg (Nat.cast (R:=ℤ));apply congrArg Finset.card;ext g;simp only[V4,BP,Am J _ _ (λ k=>M I qj J k) (AY I qj).1,Am (Y j) _ _ (λ k=>M I qj U k) (AY I qj).2,Am J _ _ (λ i=>M I qj i J) (AY I qj).1,We,VE];tauto
  rw[Cu,A4.1,A4.2.1,A4.2.2,Cx,Ct,C3];dsimp only[CP,Qd,E,FP,BF,A6,Ap,P_,C0,CN,IN];ring
 have C5:Ao (λ x=>W x.1/\W x.2)=8*E (EA m) FP FP FP+4*E Ap Ap FP FP+8*E Ap FP Ap FP:=by
  rw[BS];let O (s:Fin 4) (k:Fin (m-2)):P:=match s with | 0=>(J,Y k) | 1=>(U,Y k) | 2=>(Y k,J) | 3=>(Y k,U);let z (s1 s2:Fin 4):ℤ:=∑k1:Fin (m-2),∑k2:Fin (m-2),if O s1 k1≠O s2 k2/\¬Ce (O s1 k1) (O s2 k2) then (C (O s1 k1) (O s2 k2):ℤ) else 0
  have Bi:(∑pq∈univ.filter (λ x:P×P=>x.1≠x.2/\¬Ce x.1 x.2/\W x.1/\W x.2),(C pq.1 pq.2:ℤ)) = ∑s1:Fin 4,∑s2:Fin 4,z s1 s2:=by
   dsimp only[z];rw[<-WD,<-WD,<-WD,<-WF];symm
   refine WE (λ x _=>(O x.1.1.1 x.1.2,O x.1.1.2 x.2))
    (λ⟨⟨⟨s1,s2⟩,k1⟩,k2⟩ hx=>by simp only[V4,V9,V5,VD]at hx ⊢;exact⟨hx.1,hx.2,by fin_cases s1<;>simp[O,W,J,U,Y]<;>omega,by fin_cases s2<;>simp[O,W,J,U,Y]<;>omega⟩)
    (λ⟨⟨⟨s1,s2⟩,k1⟩,k2⟩ _ ⟨⟨⟨t1,t2⟩,l1⟩,l2⟩ _ h=>by
     have hi (a b:Fin 4) (x y:Fin (m-2)) (e:O a x=O b y):a=b/\x=y:=by fin_cases a<;>fin_cases b<;>(dsimp only[O,J,U,Y]at e;simp only[Um,P,F,Ue,Ug]at e;first | omega | exact⟨rfl,Uf (by omega)⟩)
     rcases hi s1 t1 k1 l1 (Prod.mk.inj h).1 with⟨rfl,rfl⟩;rcases hi s2 t2 k2 l2 (Prod.mk.inj h).2 with⟨rfl,rfl⟩;rfl)
    (λ⟨p,q⟩ h=>by
     simp at h
     have hx (r:P) (hr:W r):∃s:Fin 4,∃k:Fin (m-2),O s k=r:=by
      rcases r with⟨ri,rj⟩;dsimp only[W]at hr;have:=ri.isLt;have:=rj.isLt;rcases hr with⟨h1 | h1,h2,h3⟩ | ⟨h1 | h1,h2,h3⟩
      · exact⟨0,⟨rj.1-1,by omega⟩,by ext<;>simp[O,J,Y]<;>omega⟩
      · exact⟨1,⟨rj.1-1,by omega⟩,by ext<;>simp[O,U,Y]<;>omega⟩
      · exact⟨2,⟨ri.1-1,by omega⟩,by ext<;>simp[O,J,Y]<;>omega⟩
      · exact⟨3,⟨ri.1-1,by omega⟩,by ext<;>simp[O,U,Y]<;>omega⟩
     rcases hx p h.2.2.1 with⟨s1,k1,hp⟩;rcases hx q h.2.2.2 with⟨s2,k2,hq⟩;exact⟨(((s1,s2),k1),k2),by simp[hp,hq,h.1,h.2.1],by rw[hp,hq]⟩) (λ _ _=>rfl)
  rw[Bi]
  have Ax s1 s2:z s2 s1=z s1 s2:=by dsimp only[z];rw[WC];exact V3 rfl λ _ _=>V3 rfl λ _ _=>by simp only[show Ce (O s2 _) (O s1 _)↔Ce (O s1 _) (O s2 _) from ⟨DT,DT⟩,ne_comm];split_ifs;exact_mod_cast AT _ _;rfl
  have As:z 1 1=z 0 0/\z 2 2=z 0 0/\z 3 3=z 0 0/\z 2 3=z 0 1/\z 0 3=z 0 2/\z 1 2=z 0 2/\z 1 3=z 0 2:=by
   have Bo (f:Fin (m-2)->ℤ):(∑k:Fin (m-2),f k) = ∑k:Fin (m-2),f ⟨m-3-k.1,by omega⟩ :=
    WE (λ k _=>⟨m-3-k.1,by omega⟩) (λ _ _=>V5 _) (λ _ _ _ _ h=>Uf (by simp[P,F,Ue,Ug,VD,VE]at h;omega)) (λ k _=>⟨⟨m-3-k.1,by omega⟩,V5 _,Uf (by dsimp;omega)⟩) (λ _ _=>by congr 1;exact Uf (by dsimp;omega))
   have BG (σ:Fin 4->Fin 4) (φ:Fin 4->Fin (m-2)->Fin (m-2)) (T:P->P) (hφ:∀s (f:Fin (m-2)->ℤ),∑k,f k = ∑k,f (φ s k)) (hep:∀s k,O (σ s) (φ s k)=T (O s k)) (hinj:∀a b,T a=T b↔a=b) (ha:∀a b,Ce (T a) (T b)↔Ce a b) (hc:∀a b,C (T a) (T b)=C a b) s1 s2:z (σ s1) (σ s2)=z s1 s2:=by dsimp only[z];rw[hφ s1];refine V3 rfl λ k1 _=>?_;rw[hφ s2];refine V3 rfl λ k2 _=>?_;rw[hep,hep];simp only[ne_eq,hinj,ha];split_ifs;exact_mod_cast hc _ _;rfl
   have hT:=BG (λ s=>match s with | 0=>2 | 1=>3 | 2=>0 | 3=>1) (λ _ k=>k) (λ p=>(p.2,p.1)) (λ _ _=>rfl) (λ s _=>by fin_cases s<;>rfl) (λ _ _=>by simp[P,Uo,and_comm]) (λ _ _=>by simp[Ce,or_comm]) (λ a b=>(Aa a b).2.2)
   have hV:=BG (λ s=>match s with | 0=>1 | 1=>0 | 2=>2 | 3=>3) (λ s k=>if s.1<2 then k else ⟨m-3-k.1,by omega⟩) (λ p=>(rv p.1,p.2)) (λ s f=>by split_ifs;rfl;exact Bo f) (λ s k=>by have:=k.isLt;fin_cases s<;>(ext<;>simp[O,J,U,Y,rv]<;>omega)) (λ a b=>by simp[P,F,Uo,Ue,rv];have:=a.1.isLt;have:=b.1.isLt;omega) Bm (λ a b=>(Aa a b).2.1)
   have hH:=BG (λ s=>match s with | 0=>0 | 1=>1 | 2=>3 | 3=>2) (λ s k=>if 2<=s.1 then k else ⟨m-3-k.1,by omega⟩) (λ p=>(p.1,rv p.2)) (λ s f=>by split_ifs;rfl;exact Bo f) (λ s k=>by have:=k.isLt;fin_cases s<;>(ext<;>simp[O,J,U,Y,rv]<;>omega)) (λ a b=>by simp[P,F,Uo,Ue,rv];have:=a.2.isLt;have:=b.2.isLt;omega) Bp (λ a b=>(Aa a b).1)
   exact⟨hV 0 0,hT 0 0,(hH 2 2).trans (hT 0 0),hT 0 1,hH 0 2,hV 0 2,(hH 1 2).trans (hV 0 2)⟩
  have CF g (k:Fin (m-2)):AU g (O 0 k)↔DY g 2 (Y k)=true:=by simp[AU,O,J,Y,show ¬(0=m-1) by omega,show ¬(k.1+1=0) by omega,show ¬(k.1+1=m-1) by omega]
  have DF g (k:Fin (m-2)):AU g (O 1 k)↔D4 g 0 (Y k)=true:=by simp[AU,O,U,Y,show ¬(m-1=0) by omega,show ¬(k.1+1=0) by omega,show ¬(k.1+1=m-1) by omega]
  have DD g (k:Fin (m-2)):AU g (O 2 k)↔Dr g (Y k) 2=true:=by simp[AU,O,J,Y,show ¬(0=m-1) by omega,show ¬(k.1+1=0) by omega,show ¬(k.1+1=m-1) by omega]
  have Cz:z 0 0=2*E (EA m) FP FP FP:=by
   let B8 (j2 j1:ℕ):=List.replicate (j1+1) (false,false)++[(true,true)]++List.replicate (j2+1-j1) (false,false)++[(true,true)]++List.replicate (m-4-j2) (false,false);let g0 (k1 k2:Fin (m-2)):ℤ:=C (O 0 k1) (O 0 k2);change (∑k1:Fin (m-2),∑k2:Fin (m-2),if O 0 k1≠O 0 k2/\¬Ce (O 0 k1) (O 0 k2) then g0 k1 k2 else 0)=_
   simp_rw[show ∀k1 k2:Fin (m-2),(O 0 k1≠O 0 k2/\¬Ce (O 0 k1) (O 0 k2))↔(k1.1+2<=k2.1\/k2.1+2<=k1.1) from λ _ _=>by dsimp only[O,Ce];simp only[J,Y,ne_eq,Um,P,F,Ue,Ug,VD,VE];omega,
    show ∀k1 k2:Fin (m-2),(if k1.1+2<=k2.1\/k2.1+2<=k1.1 then g0 k1 k2 else 0)=(if k1.1+2<=k2.1 then g0 k1 k2 else 0)+(if k2.1+2<=k1.1 then g0 k1 k2 else 0) from λ _ _=>by split_ifs<;>omega,V6]
   rw[show (∑k1:Fin (m-2),∑k2:Fin (m-2),if k2.1+2<=k1.1 then g0 k1 k2 else 0) = ∑k1:Fin (m-2),∑k2:Fin (m-2),if k1.1+2<=k2.1 then g0 k1 k2 else 0 by rw[WC];exact V3 rfl λ _ _=>V3 rfl λ _ _=>by split_ifs;(dsimp only[g0];exact_mod_cast AT _ _);rfl,<-two_mul];congr 1
   have CX j2 (hj2:j2 < m-4) j1 (hj1:j1 < j2+1):g0 ⟨j1,by omega⟩ ⟨j2+2,by omega⟩=E (AO (B8 j2 j1)) FP FP FP:=by
    let k1:Fin (m-2):=⟨j1,by omega⟩;let k2:Fin (m-2):=⟨j2+2,by omega⟩;let q1:=O 0 k1;let q2:=O 0 k2
    have AI:q1≠q2:=by intro h;simp only[q1,q2,k1,k2,O,J,Y,Um,P,F,Ue,Ug]at h;omega
    have Ae:¬Ce q1 q2:=by dsimp only[Ce,q1,q2,O];rintro (⟨_,h | h⟩ | ⟨h,_⟩)<;>(simp only[k1,k2,J,Y,P,F,Ue,Ug]at h;omega)
    dsimp only[g0,C];rw[show univ.filter (λ g=>CB g=M q1 q2/\DR m m g)=Ac q1 q2 (AQ (Y k1) (Y k2) true true) z0 z0 z0 by rw[Ad AI Ae,Ai q1 q2 (AQ (Y k1) (Y k2) true true) z0 z0 z0];ext g;simp only[V4,q1,q2,CF,BP,CO (Y k1) (Y k2) (by dsimp[Y,k1,k2];omega) true true _ (λ k=>M q1 q2 J k) (AY q1 q2).1 (AY q1 q2).2,We,VE]]
    rw[Af AI (AQ (Y k1) (Y k2) true true) z0 z0 z0
     (AM (Qw m j1 j2 hj2 hj1) λ k=>Un (AV (by dsimp +zetaDelta;omega)) (by simp only[AQ,Y,k1,k2,Ug];split_ifs<;>first | rfl | omega))
     (AL λ _=>by dsimp +zetaDelta;omega) (AL λ _=>by dsimp +zetaDelta;omega) (AL λ _=>by dsimp +zetaDelta;omega),Au]
   have hr n (f:ℕ->ℤ):((List.range n).map f).sum = ∑j:Fin n,f j.1:=by rw[Ul f,A2]
   have CV (Ls:List (Fin 26->Xj Tet)):(Ls.map λ H=>E H FP FP FP).sum = ∑q∈ET 2,(Ls.map λ H=>DB H FP FP FP 2 q.1.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1).sum:=by induction Ls with | nil=>simp | cons x xs ih=>rw[Uq,Uw,ih];simp only[Uq,Uw,V6]<;>rfl
   have C7:(∑k1:Fin (m-2),∑k2:Fin (m-2),if k1.1+2<=k2.1 then g0 k1 k2 else 0) = ∑j2:Fin (m-4),∑j1:Fin (j2.1+1),g0 ⟨j1.1,by omega⟩ ⟨j2.1+2,by omega⟩:=by rw[WC,<-WD,<-WF,sum_sigma'];symm;exact WE (λ x _=>(⟨x.1.1+2,by omega⟩,⟨x.2.1,by omega⟩)) (λ⟨a,b⟩ _=>by have:=b.isLt;simp only[V4,V9,V5,VD,Ug];omega) (λ⟨X,b1⟩ _ ⟨a2,b2⟩ _ h=>by simp only[Um,Ue,Ug]at h;obtain rfl:X=a2:=Uf (by omega);obtain rfl:b1=b2:=Uf h.2;rfl) (λ⟨k2,k1⟩ hk=>by simp at hk;exact⟨⟨⟨k2.1-2,by omega⟩,⟨k1.1,show k1.1 < k2.1-2+1 by omega⟩⟩,V5 _,Un (Uf (by dsimp;omega)) rfl⟩) (λ _ _=>rfl)
   rw[C7,show EA m=λ l=>CJ ((((List.range (m-4)).flatMap λ j2=>(List.range (j2+1)).map λ j1=>AO (B8 j2 j1))).map (· l)) from funext λ l=>by dsimp only[B8];rw[Hc m BE l,XC];apply congrArg CJ;exact XN λ _ _=>by rw[Up];rfl]
   dsimp only[E,E2];simp_rw[Gw];rw[<-CV,XC,List.flatMap_def,List.sum_flatten,Up];(try simp only[Vm,id_eq]);rw[hr (m-4)]
   exact V3 rfl λ j2 _=>by rw[Vm,Up,hr (j2.1+1)];exact V3 rfl λ j1 _=>CX j2.1 j2.isLt j1.1 j1.isLt
  have Cq:z 0 1=E Ap Ap FP FP:=by
   rw[<-Av _ _ (Dy true m hm)];dsimp only[z];refine V3 rfl λ k1 _=>?_;rw[<-A8 _ _ (Dy true m hm)];refine V3 rfl λ k2 _=>?_;let q1:=O 0 k1;let q2:=O 1 k2;have AI:q1≠q2:=by intro h;simp only[q1,q2,O,J,U,Um,P,F,Ue,Ug]at h;omega
   have Ae:¬Ce q1 q2:=by dsimp only[Ce,q1,q2,O];rintro (⟨h,_⟩ | ⟨_,h | h⟩)<;>(simp only[J,U,Y,P,F,Ue,Ug]at h;omega)
   rw[VK ⟨AI,Ae⟩];dsimp only[C];rw[show univ.filter (λ g=>CB g=M q1 q2/\DR m m g)=Ac q1 q2 (N (Y k1) true) (N (Y k2) true) z0 z0 by rw[Ad AI Ae,Ai q1 q2 (N (Y k1) true) (N (Y k2) true) z0 z0];ext g;simp only[V4,q1,q2,CF,DF,BP,Am (Y k1) true _ (λ k=>M q1 q2 J k) (AY q1 q2).1,Am (Y k2) true _ (λ k=>M q1 q2 U k) (AY q1 q2).2,We,VE]]
   rw[Af AI (N (Y k1) true) (N (Y k2) true) z0 z0
    (AM (Hv true m k1.1 k1.isLt) λ k=>Un (AV (by dsimp +zetaDelta;omega)) (by simp only[N,Y,Ug]))
    (AM (Hv true m k2.1 k2.isLt) λ k=>Un (AV (by dsimp +zetaDelta;omega)) (by simp only[N,Y,Ug]))
    (AL λ _=>by dsimp +zetaDelta;omega) (AL λ _=>by dsimp +zetaDelta;omega),Au]
  have Cp:z 0 2=E Ap FP Ap FP:=by
   rw[<-Av _ _ (Dy true m hm)];dsimp only[z];refine V3 rfl λ k1 _=>?_;rw[<-Bu _ _ (Dy true m hm)];refine V3 rfl λ k2 _=>?_;let q1:=O 0 k1;let q2:=O 2 k2;have AI:q1≠q2:=by intro h;simp only[q1,q2,O,J,Y,Um,P,F,Ue,Ug]at h;omega
   have Ae:¬Ce q1 q2:=by dsimp only[Ce,q1,q2,O];rintro (⟨h,_⟩ | ⟨h,_⟩)<;>(simp only[J,Y,P,F,Ue,Ug]at h;omega)
   rw[VK ⟨AI,Ae⟩];dsimp only[C];rw[show univ.filter (λ g=>CB g=M q1 q2/\DR m m g)=Ac q1 q2 (N (Y k1) true) z0 (N (Y k2) true) z0 by rw[Ad AI Ae,Ai q1 q2 (N (Y k1) true) z0 (N (Y k2) true) z0];ext g;simp only[V4,q1,q2,CF,DD,BP,Am (Y k1) true _ (λ k=>M q1 q2 J k) (AY q1 q2).1,Am (Y k2) true _ (λ i=>M q1 q2 i J) (AY q1 q2).2,We,VD,VE]]
   rw[Af AI (N (Y k1) true) z0 (N (Y k2) true) z0
    (AM (Hv true m k1.1 k1.isLt) λ k=>Un (AV (by dsimp +zetaDelta;omega)) (by simp only[N,Y,Ug]))
    (AL λ _=>by dsimp +zetaDelta;omega)
    (AM (Hv true m k2.1 k2.isLt) λ i=>Un (AV (by dsimp +zetaDelta;omega)) (by simp only[N,Y,Ug]))
    (AL λ _=>by dsimp +zetaDelta;omega),Au]
  simp only[Fin.sum_univ_four,Ax 0 1,Ax 0 2,Ax 0 3,Ax 1 2,Ax 1 3,Ax 2 3,As.1,As.2.1,As.2.2.1,As.2.2.2.1,As.2.2.2.2.1,As.2.2.2.2.2.1,As.2.2.2.2.2.2,Cz,Cq,Cp];ring
 have Cf:(∑pq∈univ.filter (λ x:P×P=>x.1≠x.2/\¬Ce x.1 x.2),(C pq.1 pq.2:ℤ)) =
  Ao (λ x=>AB x.1/\AB x.2)+2*Ao (λ x=>AB x.1/\W x.2)+Ao (λ x=>W x.1/\W x.2):=by
  have BX (p q:P) (BI:p≠q) (Ae:¬Ce p q) (hor:¬(AB p\/W p)\/¬(AB q\/W q)):C p q=0:=by
   simp only[C,WI,WJ,mf];rintro g ⟨hM,hv⟩;rcases (AW p q BI g hM).mp hv with⟨_,ha | ⟨hp,hq⟩⟩;exact Ae ha;have hb r (h:AU g r):AB r\/W r:=by rcases h with⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩<;>(simp only[AB,W];have:=r.1.isLt;have:=r.2.isLt;omega)
   rcases hor with h | h;exact h (hb p hp);exact h (hb q hq)
  have CY:Ao (λ x=>W x.1/\AB x.2)=Ao (λ x=>AB x.1/\W x.2):=
   WE (λ pq _=>(pq.2,pq.1)) (λ⟨_,_⟩ h=>by simp at h ⊢;exact⟨Ne.symm h.1,λ ha=>h.2.1 (DT ha),h.2.2.2,h.2.2.1⟩) (λ _ _ _ _ h=>by simp at h;exact Un h.2 h.1) (λ⟨p,q⟩ h=>⟨(q,p),by simp at h ⊢;exact⟨Ne.symm h.1,λ ha=>h.2.1 (DT ha),h.2.2.2,h.2.2.1⟩,rfl⟩) (λ⟨p,q⟩ _=>by exact_mod_cast AT p q)
  have Bq (p:P):¬(AB p/\W p):=λ⟨h1,h2⟩=>by simp only[AB,W]at h1 h2;omega
  have h4:(∑pq∈univ.filter (λ x:P×P=>x.1≠x.2/\¬Ce x.1 x.2),(C pq.1 pq.2:ℤ))=Ao (λ x=>AB x.1/\AB x.2)+Ao (λ x=>AB x.1/\W x.2)+Ao (λ x=>W x.1/\AB x.2)+Ao (λ x=>W x.1/\W x.2):=by
   simp only[BS,WF,<-V6];refine V3 rfl λ x _=>?_;by_cases hS:x.1≠x.2/\¬Ce x.1 x.2
   · simp only[ne_eq,hS.1,hS.2,VF,VD,if_true,↓reduceIte]
     convert UI (AB x.1) (W x.1) (AB x.2) (W x.2) (C x.1 x.2:ℤ) (Bq x.1) (Bq x.2) λ h=>by exact_mod_cast BX x.1 x.2 hS.1 hS.2 h
   · have e (Q:Prop):¬(x.1≠x.2/\¬Ce x.1 x.2/\Q):=λ h=>hS ⟨h.1,h.2.1⟩;rw[VJ hS,VJ (e _),VJ (e _),VJ (e _),VJ (e _)];ring
  rw[h4,CY];ring
 have Bz:(∑pq∈univ.filter (λ x:P×P=>x.1≠x.2),(C pq.1 pq.2:ℤ))=4*((m:ℤ)-2)*((m:ℤ)-3)*Kc m+2*J5 m:=by rw[<-sum_filter_add_sum_filter_not _ (λ x:P×P=>Ce x.1 x.2)];simp only[filter_filter];rw[Bd,Cf,DC,DK,C5];dsimp only[Cv,J5,Bk,CP,E,FP,BF,A6,Ap,P_,C0,CN,IN];ring
 have CG:(2:ℤ)*((univ.filter λ g:G->G->Bool=>DR m m g/\By (CB g)=2).card:ℤ) = ∑pq∈univ.filter (λ x:P×P=>x.1≠x.2),(C pq.1 pq.2:ℤ):=by exact_mod_cast BJ
 rw[Bz,BQ,Bj]at CG;linarith
open Classical in
lemma M1(m:ℕ) (hm:2<=m): 2*(a (6+m):ℤ)=147*(m:ℤ)^4+818*(m:ℤ)^3+1957*(m:ℤ)^2+2742*(m:ℤ)+2168:=by
 have B:a (6+m)=(univ.filter λ g:Fin (6+m)->Fin (6+m)->Bool=>DR m m g).card:=by
  rw[IR (by omega),XT];congr 1;ext g
  simp only[V4,V5,VD];simp only[Pg,DR,BlockSums,FS,Mo,Adj,Ce,show 6+m-3=3+m by omega,show ∀k,k+(3+m)<=6+m↔k<=3 by intro k;omega]
 have C:(univ.filter λ g:Fin (6+m)->Fin (6+m)->Bool=>DR m m g).card = ∑s∈range 5,(univ.filter λ g:Fin (6+m)->Fin (6+m)->Bool=>DR m m g/\By (CB g)=s).card:=by
  rw[<-WW]
  · congr 1;ext g;simp only[WX,mem_range,mf];exact⟨λ D=>⟨By (CB g),by have:=HF D.1;omega,D,rfl⟩,λ⟨_,_,D,_⟩=>D⟩
  · intro _ _ _ _ F;exact disjoint_filter.mpr λ _ _ H G=>F (H.2.symm.trans G.2)
 have A:(univ.filter λ g:Fin (6+m)->Fin (6+m)->Bool=>DR m m g/\By (CB g)=3).card=0:=by rw[WI,WJ];intro g E;rw[mf]at E;exact Ph hm E.1 E.2
 rw[B,C,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_one];push_cast;have I:=LZ m hm;have H:=Lb m hm;have G:=Lc m hm;have J:=LJ m hm;rw[A,Vq];linarith
end
section
open PowerSeries
def F7(m:ℤ):ℤ:=147*m^4+818*m^3+1957*m^2+2742*m+2168
lemma Pb(m:ℤ):F7 m-5*F7 (m-1)+10*F7 (m-2)-10*F7 (m-3)+5*F7 (m-4)-F7 (m-5)=0:=by unfold F7;ring
lemma Mn(M1:∀m:ℕ,2<=m->2*(a (6+m):ℤ)=F7 m): ∀n:ℕ,12 < n->(a n:ℤ)=5*a (n-1)-10*a (n-2)+10*a (n-3)-5*a (n-4)+a (n-5):=λ n I=>by
 have A k (hk:k<=5):2*(a (n-k):ℤ)=F7 ((n:ℤ)-6-k):=by have B:=M1 (n-k-6) (by omega);rw[show 6+(n-k-6)=n-k by omega,show ((n-k-6:ℕ):ℤ)=(n:ℤ)-6-k by omega]at B;exact B
 have E:=A 0 (by omega);have F:=A 1 (by omega);have D:=A 2 (by omega)
 have H:=A 3 (by omega);have G:=A 4 (by omega);have C:=A 5 (by omega)
 have J:=Pb ((n:ℤ)-6);simp only[Nat.sub_zero,Vq,sub_zero]at E;simp only[Vr,Nat.cast_ofNat]at F D H G C;linarith
lemma Nl(M:a 5=1) (O:a 6=540) (L:a 7=4120) (M1:∀m:ℕ,2<=m->2*(a (6+m):ℤ)=F7 m): mk (λ n=>if n<5 then (0:ℚ) else (a n:ℚ))*(1-X)^5 = X^5+535*X^6+1430*X^7-3022*X^8+5865*X^9-4405*X^10+1564*X^11-204*X^12 /\ ∀n:ℕ,12 < n->(a n:ℤ)=5*a (n-1)-10*a (n-2)+10*a (n-3)-5*a (n-4)+a (n-5):=by
 have G:=Mn M1;refine⟨?_,G⟩;have E m (hm:2<=m):(a (6+m):ℚ)=(F7 m:ℚ)/2:=by have:(2:ℚ)*(a (6+m):ℚ)=(F7 m:ℚ):=(by exact_mod_cast M1 m hm);linarith
 have Q:(a 8:ℚ)=12188:=by have:=E 2 (by omega);norm_num [F7]at this;exact this
 have K:(a 9:ℚ)=31000:=by have:=E 3 (by omega);norm_num [F7]at this;exact this
 have H:(a 10:ℚ)=67216:=by have:=E 4 (by omega);norm_num [F7]at this;exact this
 have I:(a 11:ℚ)=129464:=by have:=E 5 (by omega);norm_num [F7]at this;exact this
 have J:(a 12:ℚ)=228136:=by have:=E 6 (by omega);norm_num [F7]at this;exact this
 let F:PowerSeries ℚ:=mk λ n=>if n<5 then (0:ℚ) else (a n:ℚ);change F*(1-X)^5=_
 rw[show F*(1-X)^5=F-C 5*(F*X)+C 10*(F*X^2)-C 10*(F*X^3)+C 5*(F*X^4)-F*X^5 by simp only[map_ofNat];ring,
    show (X^5+535*X^6+1430*X^7-3022*X^8+5865*X^9-4405*X^10+1564*X^11-204*X^12:PowerSeries ℚ) =
     X^5+C 535*X^6+C 1430*X^7-C 3022*X^8+C 5865*X^9-C 4405*X^10+C 1564*X^11-C 204*X^12 by simp only[map_ofNat]]
 ext n;have hm k:coeff n (F*X^k)=if k<=n then coeff (n-k) F else 0:=by rw[WZ,coeff_X_pow_mul']
 have P:coeff n (F*X)=if 1<=n then coeff (n-1) F else 0:=by simpa[pow_one] using hm 1
 have N k:coeff k F=if k<5 then (0:ℚ) else (a k:ℚ):=by simp[F]
 simp only[map_sub,map_add,coeff_C_mul,coeff_X_pow,P,hm];by_cases R:n<=12
 · interval_cases n<;>simp[N,M,O,L,Q,K,H,I,J]<;>norm_num
 · have S:(a n:ℚ)=5*(a (n-1):ℚ)-10*(a (n-2):ℚ)+10*(a (n-3):ℚ)-5*(a (n-4):ℚ)+(a (n-5):ℚ):=by exact_mod_cast G n (by omega)
   have D {k} (hk:k<=5):k<=n:=by omega
   have A {k} (hk:k<=12):n≠k:=by omega
   have B {k} (hk:k<=5):¬(n-k<5):=by omega
   simp only[D (by omega:1<=5),D (by omega:2<=5),D (by omega:3<=5),D (by omega:4<=5),D (VM 5),
    A (by omega:5<=12),A (by omega:6<=12),A (by omega:7<=12),A (by omega:8<=12),
    A (by omega:9<=12),A (by omega:10<=12),A (by omega:11<=12),A (VM 12),
    ↓reduceIte,N,B (by omega:0<=5),B (by omega:1<=5),B (by omega:2<=5),
    B (by omega:3<=5),B (by omega:4<=5),B (VM 5),Nat.sub_zero,show ¬n<5 by omega]
   linarith
lemma main_proof : mk (λ n=>if n<5 then (0:ℚ) else (a n:ℚ))*(1-X)^5 = X^5+535*X^6+1430*X^7-3022*X^8+5865*X^9-4405*X^10 + 1564*X^11-204*X^12 /\ ∀n:ℕ,12 < n -> (a n:ℤ)=5*a (n-1)-10*a (n-2)+10*a (n-3)-5*a (n-4)+a (n-5):=
 Nl Sm TY Sl M1
end
end OMA.A146123Proof
theorem OMA.solution:type_of% @OMA.S_oeis_a146123.main:=OMA.A146123Proof.main_proof

