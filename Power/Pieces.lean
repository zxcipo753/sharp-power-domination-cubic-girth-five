module
public import Power.Repair
@[expose] public section

/-!
Treat the five-vertex set directly. For the larger piece, work with its ten
vertices apart from h. The only possible edge out of this core goes to h.
Return a one- or two-seed split certificate for the original component.
-/
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

open scoped Classical
variable {O T : V → Prop} {D S A B K Z P : Finset V} {a b c p : V}

variable {F : Finset V} {v x h y z w t : V}

theorem thin_exit (g : High G) (r : Cubic G) (s : Sound G O) (reg : Region G O D)
    (pd : P ⊆ D) (ap : a ∈ P)
    (two : ∃ b ∈ P, ∃ c ∈ P, b ≠ c ∧ G.Adj a b ∧ G.Adj a c)
    (closed : ∀ b ∈ P, b ≠ a → ∀ c, R G O b c → c ∈ P) :
    edges G O P (D \ P) ≤ 1 := by
  obtain ⟨b,bp,c,cp,ne,ab,ac⟩ := two
  have deg := edge_degree g r s reg (show ({a} : Finset V) ⊆ D from singleton_subset_iff.mpr (pd ap))
  rw [esplit G O _ pd,card_singleton] at deg
  have := edge_two (mem_singleton_self a) bp cp ne
    (black (reg.free _ (pd ap)) (reg.free _ (pd bp)) ab)
    (black (reg.free _ (pd ap)) (reg.free _ (pd cp)) ac)
  rw [esplit' G O _ (singleton_subset_iff.mpr ap)]
  have zero : edges G O (P \ {a}) (D \ P) = 0 := by
    apply sum_eq_zero
    intro i hi
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨dj,e⟩ := mem_filter.mp hj
    obtain ⟨ip,ni⟩ := mem_sdiff.mp hi
    exact (mem_sdiff.mp dj).2 (closed i ip (by simpa using ni) j e)
  omega

variable [Fintype V]

theorem fort_stay (r : Cubic G) (s : Sound G O) (f : Fort G F)
    (free : ∀ a ∈ F, ¬ O a) (ha : a ∈ F) (e : R G O a b) :
    b ∈ rest (hood G F) O := by
  refine in_rest.mpr ⟨in_hood.mpr ?_,e.2.1⟩
  rcases e.2.2.2 with ab|⟨p,op,ap,bp⟩
  · exact .inr ⟨a,ha,ab⟩
  obtain ⟨c,hc,ne,pc⟩ := f.2 p (fun hp => free _ hp op) a ha ap.symm
  obtain ⟨q,oq,pq⟩ := s.2 p op
  have na := free _ ha
  have nc := free _ hc
  rcases full r ap.symm pc pq ne.symm (by grind) (by grind) b bp.symm with eq|eq|eq
  · exact .inl (eq.symm ▸ ha)
  · exact .inl (eq.symm ▸ hc)
  exact (e.2.1 (eq ▸ oq)).elim

theorem little (g : High G) (r : Cubic G) (s : Sound G O) (h : Component G O D)
    (sub : F ⊆ D) (f : Fort G F) (k : F.card = 4)
    (low : (missing G F O).card ≤ 1) : Splits G O D := by
  have free := fun a (m : a ∈ F) => h.free _ (sub m)
  obtain ⟨a,ha,na,done⟩ := finish g r s f k free (Or.inl (by omega))
  rw [move_eq] at done
  let P := rest (hood G F) O
  have split : P = F ∪ missing G F O := label_split free
  have sz : P.card = F.card + (missing G F O).card := label_size G free
  have pd : P ⊆ D := hood_sub h.toRegion sub
  have ap : a ∈ P := in_rest.mpr ⟨in_hood.mpr ha,na⟩
  have sol : Solves G O P {a} := ⟨singleton_subset_iff.mpr ap,
    fun i hi => (done i (in_hood.mp (in_rest.mp hi).1)).1⟩
  rcases Nat.eq_zero_or_pos (missing G F O).card with eq|pos
  · have pf : P = F := by rw [split,card_eq_zero.mp eq,union_empty]
    have rg : Region G O P := ⟨fun _ m => h.free _ (pd m),fun _ m _ e =>
      fort_stay r s f free (pf ▸ m) e⟩
    have dp := h.minimal P pd ⟨a,ap⟩ rg
    rw [Subset.antisymm dp pd]
    exact whole ⟨a,ap⟩ sol (by simp) (by rw [card_singleton]; omega)
  obtain ⟨p,mp⟩ := card_eq_one.mp (show (missing G F O).card = 1 by omega)
  have pm : p ∈ missing G F O := by simp [mp]
  obtain ⟨_,np,hp,_⟩ := mem_filter.mp pm
  obtain ⟨i,j,_,fi,fj,ne,ip,jp⟩ := pair_of f np (.inr hp)
  have fp : F ⊆ P := split.symm ▸ subset_union_left
  refine ⟨_,split_exit g r s h (by simp) pd sol (by rw [card_singleton]; omega) ⟨a,ap⟩ ?_⟩
  apply thin_exit g r s h.toRegion pd (show p ∈ P by simp [split,pm])
  · exact ⟨i,fp fi,j,fp fj,ne,ip.symm,jp.symm⟩
  intro b bp ne c e
  have bf : b ∈ F := by simpa [split,mp,ne] using bp
  exact fort_stay r s f free bf e

noncomputable def core (G : SimpleGraph V) (F : Finset V) (v x : V) :=
  insert v (insert x (hood G F))

theorem core_size (u : Critical G O F v x h y z w t)
    (none : ∀ p, Sees G F p → ¬ O p) :
    (core G F v x).card = 10 ∧ v ∉ hood G F ∧ x ∉ hood G F ∧
      ∀ p ∈ core G F v x, ¬ O p := by
  have eq : rest (hood G F) O = hood G F := by
    ext p; simp; exact fun m => none _ m
  have sz := label_size G u.free
  rw [eq,u.four,u.ports,card_eq_four.mpr ⟨y,z,w,t,u.yz,u.yw,u.yt,u.zw,u.zt,u.wt,rfl⟩] at sz
  have part := label_split (G := G) u.free
  rw [eq,u.ports] at part
  have nv : v ∉ hood G F := by simp [part,u.vf,u.vy.ne,u.vz.ne,u.vw,u.vt]
  have nx : x ∉ hood G F := by simp [part,u.xf,u.xy,u.xz,u.xw,u.xnt]
  refine ⟨by simp [core,nv,nx,u.vx.ne,sz],nv,nx,?_⟩
  intro p m
  simp only [core,mem_insert,in_hood] at m
  rcases m with rfl|rfl|m
  · exact u.nv
  · exact u.nx
  exact none _ m

theorem core_closed (u : Critical G O F v x h y z w t)
    (none : ∀ p, Sees G F p → ¬ O p) (r : Cubic G) (xt : G.Adj x t) :
    ∀ p ∈ core G F v x, ∀ q, G.Adj p q → q ∈ core G F v x ∨ q = h := by
  let C := core G F v x
  have cv : v ∈ C := by simp [C,core]
  have cx : x ∈ C := by simp [C,core]
  have cf : F ⊆ C := fun a ha => by simp [C,core,Sees,ha]
  have mp : ∀ p, p = y ∨ p = z ∨ p = w ∨ p = t → p ∈ C := by
    intro p ep
    obtain ⟨a,b,_,ha,_,_,ap,_⟩ := u.pair ep
    exact mem_insert_of_mem (mem_insert_of_mem (in_hood.mpr (.inr ⟨a,ha,ap⟩)))
  have endp : ∀ p, p = y ∨ p = z ∨ p = w ∨ p = t → ∀ j, j ∉ F → G.Adj p j →
      (j ∈ C ∨ j = h) → ∀ q, G.Adj p q → q ∈ C ∨ q = h := by
    intro p ep j nf e m q pq
    obtain ⟨a,b,_,ha,hb,ab,ap,bp⟩ := u.pair ep
    rcases full r ap.symm bp.symm e ab (by grind) (by grind) q pq with eq|eq|eq
    · exact .inl (eq.symm ▸ cf ha)
    · exact .inl (eq.symm ▸ cf hb)
    exact eq.symm ▸ m
  intro p cp q pq
  change q ∈ C ∨ _
  simp only [core,mem_insert,in_hood] at cp
  rcases cp with eq|eq|m
  · subst p
    rcases full r u.vx u.vy u.vz u.xy u.xz u.yz q pq with e|e|e
    · exact .inl (e.symm ▸ cx)
    · exact .inl (mp _ (by simp [e]))
    · exact .inl (mp _ (by simp [e]))
  · subst p
    have oh := u.oh
    have nv := u.nv
    have nt := u.nt
    rcases full r u.vx.symm u.xh xt (by grind) u.vt (by grind) q pq with e|e|e
    · exact .inl (e.symm ▸ cv)
    · exact .inr e
    · exact .inl (mp _ (by simp [e]))
  by_cases pf : p ∈ F
  · exact .inl (mem_insert_of_mem (mem_insert_of_mem (in_hood.mpr (.inr ⟨p,pf,pq⟩))))
  have miss : p ∈ missing G F O := mem_filter.mpr ⟨mem_univ _,pf,m.resolve_left pf,none _ m⟩
  simp [u.ports] at miss
  rcases miss with eq|eq|eq|eq <;> subst p
  · exact endp y (by simp) v u.vf u.vy.symm (.inl cv) _ pq
  · exact endp z (by simp) v u.vf u.vz.symm (.inl cv) _ pq
  · exact endp w (by simp) h (fun m => u.free _ m u.oh) u.wh (.inr rfl) _ pq
  exact endp t (by simp) x u.xf xt.symm (.inl cx) _ pq

theorem exceptional_bound {I : V → Prop} {L : Finset V}
    (g : High G) (r : Cubic G) (s : Sound G I) (hL : Component G I L)
    (u : Critical G O F v x h y z w t)
    (exc : Exceptional G O F v x h t) (sub : core G F v x ⊆ L) : Splits G I L := by
  obtain ⟨xt,none,a,fa,go⟩ := exc
  let C := core G F v x
  obtain ⟨sz,_,_,free⟩ := core_size u none
  have closed := core_closed u none r xt
  have ca : a ∈ C := by simp [C,core,Sees,fa]
  have cx : x ∈ C := by simp [C,core]
  have cw : w ∈ C := by
    obtain ⟨i,j,_,hi,_,_,iw,_⟩ := u.pair (p := w) (by simp)
    exact mem_insert_of_mem (mem_insert_of_mem (in_hood.mpr (.inr ⟨i,hi,iw⟩)))
  have finishC : ∀ b, Interior G (Advance G I {b,a}) h →
      ∀ p ∈ C, Advance G I {b,a} p := by
    intro b bh
    have ia : Interior G (Advance G I {b,a}) a := by
      exact ⟨.start (.inr (.inl (by simp))),fun _ e => .start (.inr (.inr ⟨a,by simp,e⟩))⟩
    obtain ⟨tv,tx,ok⟩ := go _ (seen_closed _ _) (fun p m o => (none p (in_hood.mp m) o).elim) bh ia
    intro p m
    simp only [C,core,mem_insert,in_hood] at m
    rcases m with rfl|rfl|m
    · exact tv
    · exact tx
    exact (ok _ m).1
  have small : ∀ b : V, ({b,a} : Finset V).card ≤ 2 := fun b => by
    by_cases e : b = a <;> simp [e]
  by_cases oh : I h
  · have rg : Region G I C := by
      refine ⟨fun _ m => hL.free _ (sub m),?_⟩
      intro p cp q e
      rcases e.2.2.2 with pq|⟨i,oi,pi,qi⟩
      · exact (closed _ cp _ pq).resolve_right (fun eq => e.2.1 (eq.symm ▸ oh))
      have eq := (closed _ cp _ pi).resolve_left (fun m => hL.free _ (sub m) oi)
      subst i
      obtain ⟨j,oj,hj⟩ := s.2 h oh
      have nx := hL.free _ (sub cx)
      have nw := hL.free _ (sub cw)
      rcases full r u.xh.symm u.wh.symm hj u.xw (by grind) (by grind) _ qi.symm with e'|e'|e'
      · exact e'.symm ▸ cx
      · exact e'.symm ▸ cw
      exact (e.2.1 (e'.symm ▸ oj)).elim
    have eq := Subset.antisymm (hL.minimal C sub ⟨x,cx⟩ rg) sub
    have tx : Advance G I {x,a} x := .start (.inr (.inl (by simp)))
    obtain ⟨j,oj,hj⟩ := s.2 h oh
    have nx := hL.free _ (sub cx)
    have hh := inside r (seen_closed _ _) (old {x,a} h oh) u.xh.symm hj
      (by grind) tx (old _ _ oj)
    rw [eq]
    exact whole ⟨x,cx⟩ ⟨insert_subset cx (singleton_subset_iff.mpr ca),finishC x hh⟩
      (small x) (by have := small x; change C.card = 10 at sz; omega)
  have hl := hL.stay x (sub cx) h (black (hL.free _ (sub cx)) oh u.xh)
  have pd : insert h C ⊆ L := insert_subset hl sub
  have hi : Interior G (Advance G I {h,a}) h :=
    ⟨.start (.inr (.inl (by simp))),fun _ e => .start (.inr (.inr ⟨h,by simp,e⟩))⟩
  have sol : Solves G I (insert h C) {h,a} := by
    refine ⟨insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem ca)),?_⟩
    intro p m
    rcases mem_insert.mp m with eq|cp
    · exact eq.symm ▸ hi.1
    exact finishC h hi p cp
  have nh : h ∉ C := fun m => free _ m u.oh
  refine ⟨_,split_exit g r s hL (small h) pd sol ?_ ⟨h,mem_insert_self _ _⟩ ?_⟩
  · rw [card_insert_of_notMem nh]
    change C.card = 10 at sz
    have := small h
    omega
  apply thin_exit g r s hL.toRegion pd (mem_insert_self _ _)
  · exact ⟨x,mem_insert_of_mem cx,w,mem_insert_of_mem cw,u.xw,u.xh.symm,u.wh.symm⟩
  intro p cp ne q e
  have pc := (mem_insert.mp cp).resolve_left ne
  have tight : ∀ i, G.Adj p i → i ∈ insert h C := fun i m => mem_insert.mpr (closed p pc i m).symm
  rcases e.2.2.2 with pq|⟨i,oi,pi,_⟩
  · exact tight q pq
  exact (hL.free _ (pd (tight i pi)) oi).elim

end PD
