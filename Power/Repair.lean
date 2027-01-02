module
public import Power.Packing
@[expose] public section

/-!
Try port t first. Its two labels are observed. If a third is observed, the last
one follows. Otherwise w joins the other two labels and there is no old port.
A direct edge across these two pairs gives a label seed when xt is blue. For a
black xt the same label works together with h in the single-exit reduction.
-/
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

open scoped Classical
variable {O T : V → Prop} {D S A B K Z P : Finset V} {a b c p : V}

variable {F : Finset V} {v x h y z w t d : V}

def Blue (G : SimpleGraph V) (O : V → Prop) (a b : V) : Prop :=
  ∃ p, O p ∧ G.Adj a p ∧ G.Adj b p

structure Frame (G : SimpleGraph V) (O : V → Prop) (v x h y z w t : V) : Prop where
  oh : O h
  nv : ¬ O v
  nx : ¬ O x
  nw : ¬ O w
  nt : ¬ O t
  vx : G.Adj v x
  vy : G.Adj v y
  vz : G.Adj v z
  xh : G.Adj x h
  wh : G.Adj w h
  xt : G.Adj x t ∨ Blue G O x t
  xy : x ≠ y
  xz : x ≠ z
  xw : x ≠ w
  xnt : x ≠ t
  yz : y ≠ z
  yw : y ≠ w
  yt : y ≠ t
  zw : z ≠ w
  zt : z ≠ t
  wt : w ≠ t
  vw : v ≠ w
  vt : v ≠ t

structure Critical [Fintype V] (G : SimpleGraph V) (O : V → Prop) (F : Finset V)
    (v x h y z w t : V) : Prop extends Frame G O v x h y z w t where
  fort : Fort G F
  four : F.card = 4
  free : ∀ a ∈ F, ¬ O a
  vf : v ∉ F
  xf : x ∉ F
  ports : missing G F O = {y,z,w,t}

def Fixed (G : SimpleGraph V) (F : Finset V) (v x : V) (T : V → Prop) :=
  T v ∧ T x ∧ ∀ a, Sees G F a → Interior G T a

def Paired (G : SimpleGraph V) (F : Finset V) (p a b : V) :=
  p ∉ F ∧ a ∈ F ∧ b ∈ F ∧ a ≠ b ∧ G.Adj a p ∧ G.Adj b p

theorem pair_of (f : Fort G F) (np : p ∉ F) (h : Sees G F p) :
    ∃ a b, Paired G F p a b := by
  obtain ⟨a,ha,e⟩ := h.resolve_left np
  obtain ⟨b,hb,ne,bp⟩ := f.2 p np a ha e.symm
  exact ⟨a,b,np,ha,hb,ne.symm,e,bp.symm⟩

theorem share (g : High G) (ab : a ≠ b) (ap : G.Adj a p) (bp : G.Adj b p)
    (ac : G.Adj a c) (bc : G.Adj b c) : p = c :=
  (g.2 _ _ _ _ ap bp.symm bc ac.symm).resolve_left ab

variable [Fintype V]

theorem Critical.pair (u : Critical G O F v x h y z w t)
    (m : p = y ∨ p = z ∨ p = w ∨ p = t) : ∃ a b, Paired G F p a b := by
  have hp : p ∈ missing G F O := by simpa [u.ports]
  obtain ⟨_,np,i,_⟩ := mem_filter.mp hp
  exact pair_of u.fort np (.inr i)

theorem Critical.other_side (u : Critical G O F v x h y z w t) (s : Sound G O)
    (le : ∀ a, O a → T a) (tx : T x) (tw : T w) (tt : T t) :
    ∀ p, Sees G F p → p ∉ F → p ≠ y → p ≠ z → T p ∧ ∃ q, q ∉ F ∧ T q ∧ G.Adj p q := by
  intro p hp np py pz
  by_cases op : O p
  · obtain ⟨q,oq,pq⟩ := s.2 p op
    exact ⟨le p op,q,fun fq => u.free _ fq oq,le q oq,pq⟩
  have mp : p ∈ missing G F O := mem_filter.mpr
    ⟨mem_univ _,np,hp.resolve_left np,op⟩
  simp [u.ports,py,pz] at mp
  rcases mp with rfl|rfl
  · exact ⟨(by assumption),h,fun fh => u.free _ fh u.oh,le h u.oh,u.wh⟩
  rcases u.xt with e|⟨j,oj,xj,tj⟩
  · exact ⟨by assumption,x,u.xf,tx,e.symm⟩
  exact ⟨by assumption,j,fun fj => u.free _ fj oj,le _ oj,tj⟩

structure Ready (G : SimpleGraph V) (O T : V → Prop) (x w t : V) : Prop where
  cl : Closed G T
  le : ∀ a, O a → T a
  tx : T x
  tw : T w
  tt : T t

variable (u : Critical G O F v x h y z w t) (g : High G) (r : Cubic G) (s : Sound G O)
include u g r s

theorem crossing (j : Ready G O T x w t) (ha : a ∈ F) (hb : b ∈ F) (ta : T a) (nb : ¬ T b) :
    G.Adj a b ∨ (G.Adj a y ∧ G.Adj b y) ∨ (G.Adj a z ∧ G.Adj b z) := by
  have ne : a ≠ b := by grind
  obtain ⟨p,e,hp|⟨np,pb⟩⟩ := (leg_bijective g r u.fort u.four ha).1 b hb ne
  · exact .inl (hp ▸ e)
  by_cases py : p = y
  · subst p; exact .inr (.inl ⟨e,pb.symm⟩)
  by_cases pz : p = z
  · subst p; exact .inr (.inr ⟨e,pb.symm⟩)
  obtain ⟨tp,q,nq,tq,pq⟩ := u.other_side s j.le j.tx j.tw j.tt p (.inr ⟨a,ha,e⟩) np py pz
  exact (nb ((inside r j.cl tp pq e.symm (by grind) tq ta).2 b pb)).elim

omit r s in
theorem yz_free (ha : a ∈ F) (ay : G.Adj a y) (az : G.Adj a z) : False :=
  u.yz (share g (show v ≠ a by have := u.vf; grind) u.vy ay u.vz az)

theorem direct_of_two (j : Ready G O T x w t) (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
    (ne : a ≠ b) (ta : T a) (tb : T b) (nc : ¬ T c) : G.Adj a c ∨ G.Adj b c := by
  have p := crossing u g r s j ha hc ta nc
  have q := crossing u g r s j hb hc tb nc
  have yy := port_unique g r u.fort u.four ha hb hc ne
    (p := y) (by obtain ⟨_,_,m⟩ := u.pair (Or.inl rfl); exact m.1)
  have zz := port_unique g r u.fort u.four ha hb hc ne
    (p := z) (by obtain ⟨_,_,m⟩ := u.pair (Or.inr (.inl rfl)); exact m.1)
  have := yz_free u g hc
  grind

theorem all_of_three (j : Ready G O T x w t) (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ta : T a) (tb : T b) (tc : T c) :
    ∀ d ∈ F, T d := by
  intro d hd
  by_contra nd
  have e := direct_of_two u g r s j ha hb hd ab ta tb nd
  have l := direct_of_two u g r s j ha hc hd ac ta tc nd
  have m := direct_of_two u g r s j hb hc hd bc tb tc nd
  have m1 := matching g r u.fort u.four hd ha hb ab
  have m2 := matching g r u.fort u.four hd ha hc ac
  have m3 := matching g r u.fort u.four hd hb hc bc
  grind [SimpleGraph.adj_comm]

omit s in
theorem finish_labels (cl : Closed G T) (le : ∀ p, Sees G F p → O p → T p)
    (tx : T x) (tw : T w) (tt : T t) (all : ∀ a ∈ F, T a) :
    Fixed G F v x T := by
  have label : ∀ a ∈ F, Interior G T a := by
    intro a ha
    refine ⟨all _ ha,?_⟩
    intro p e
    have ifmiss : ∀ b, G.Adj a b → ¬ T b → b = y ∨ b = z := by
      intro b ab nb
      have nf : b ∉ F := fun m => nb (all _ m)
      by_contra! bad
      have ob : ¬ O b := fun o => nb (le b (.inr ⟨a,ha,ab⟩) o)
      have m : b ∈ missing G F O := mem_filter.mpr ⟨mem_univ _,nf,⟨a,ha,ab⟩,ob⟩
      simp [u.ports,bad.1,bad.2] at m
      grind
    by_contra nt
    obtain ⟨b,ba,ne,nb⟩ := other cl (all _ ha) e.symm nt
    have := ifmiss b ba.symm nb
    have := ifmiss p e nt
    have := yz_free u g ha
    have ab := ba.symm
    grind
  have fin : ∀ p, Sees G F p → Interior G T p := by
    intro p m
    by_cases pf : p ∈ F
    · exact label _ pf
    obtain ⟨a,b,_,ha,hb,ab,ap,bp⟩ := pair_of u.fort pf m
    exact inside r cl ((label _ ha).2 _ ap) ap.symm bp.symm ab (all _ ha) (all _ hb)
  obtain ⟨a,b,_,ha,_,_,ay,_⟩ := u.pair (Or.inl rfl)
  exact ⟨(fin y (.inr ⟨a,ha,ay⟩)).2 _ u.vy.symm,tx,fin⟩

omit s in
theorem complete (j : Ready G O T x w t) (all : ∀ a ∈ F, T a) :
    Fixed G F v x T :=
  finish_labels u g r j.cl (fun p _ => j.le p) j.tx j.tw j.tt all

omit u g r s [Fintype V] in
theorem from_seed (G : SimpleGraph V) (O : V → Prop) (a : V) : Interior G (Advance G O {a}) a :=
  ⟨.start (.inr (.inl (by simp))),fun _ e => .start (.inr (.inr ⟨a,by simp,e⟩))⟩

omit g r s in
theorem red_ready (g' : Cubic G) (s' : Sound G O) : Ready G O (Advance G O {t}) x w t := by
  have cl := (advance_sound g' s' {t}).1
  have it := from_seed G O t
  have tx : Advance G O {t} x := by
    rcases u.xt with e|⟨j,oj,xj,tj⟩
    · exact it.2 _ e.symm
    exact (port_blue g' s' cl (old _) u.nt u.nx tj xj oj).mp it.1
  exact ⟨cl,old _,tx,(port_blue g' s' cl (old _) u.nx u.nw u.xh u.wh u.oh).mp tx,it.1⟩

omit u g r s [Fintype V] in
theorem switch_pair (m : Paired G F p a b) : Paired G F p b a :=
  ⟨m.1,m.2.2.1,m.2.1,m.2.2.2.1.symm,m.2.2.2.2.2,m.2.2.2.2.1⟩

omit u g r s [Fintype V] in
theorem pair_force (r : Cubic G) (cl : Closed G T) (m : Paired G F p a b)
    (ex : x ∉ F) (xp : G.Adj x p) (tx : T x) (tp : T p) (ta : T a) : T b := by
  obtain ⟨_,ha,_,_,ap,bp⟩ := m
  exact (inside r cl tp xp.symm ap.symm (by grind) tx ta).2 _ bp.symm

omit s in
theorem sealed (pt : Paired G F t a b) (pw : Paired G F w c d)
    (eq : ∀ q ∈ F, q = a ∨ q = b ∨ q = c ∨ q = d)
    (ta : T a) (tb : T b) (nc : ¬ T c) (nd : ¬ T d)
    (cl : Closed G T) (le : ∀ q, O q → T q) (so : Sound G O) :
    ∀ p, Sees G F p → ¬ O p := by
  intro p m op
  have np : p ∉ F := fun l => u.free _ l op
  obtain ⟨i,j,_,hi,hj,ne,ip,jp⟩ := pair_of u.fort np m
  have same := port_blue r so cl le (u.free _ hi) (u.free _ hj) ip jp op
  have ht : (i = a ∧ j = b) ∨ (i = b ∧ j = a) → p = t := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact share g ne ip jp pt.2.2.2.2.1 pt.2.2.2.2.2
    · exact share g ne ip jp pt.2.2.2.2.2 pt.2.2.2.2.1
  have hw : (i = c ∧ j = d) ∨ (i = d ∧ j = c) → p = w := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact share g ne ip jp pw.2.2.2.2.1 pw.2.2.2.2.2
    · exact share g ne ip jp pw.2.2.2.2.2 pw.2.2.2.2.1
  have := eq i hi
  have := eq j hj
  have := u.nt
  have := u.nw
  grind

omit g s in
theorem pair_finish (pt : Paired G F t a b) (pw : Paired G F w c d)
    (ac : G.Adj a c) (eq : ∀ q ∈ F, q = a ∨ q = b ∨ q = c ∨ q = d)
    (cl : Closed G T) (le : ∀ q, Sees G F q → O q → T q)
    (th : T h) (ext : ∀ i, G.Adj t i → O i → T i) (ia : Interior G T a)
    (tx : T x) (tw : T w) (gg : High G) : Fixed G F v x T := by
  have tt := ia.2 _ pt.2.2.2.2.1
  have tb : T b := by
    rcases u.xt with e|⟨i,oi,_,ti⟩
    · exact pair_force r cl pt u.xf e tx tt ia.1
    exact pair_force r cl pt (fun fi => u.free _ fi oi) ti.symm (ext _ ti oi) tt ia.1
  have tc := ia.2 _ ac
  have td := pair_force r cl pw (show h ∉ F from fun fh => u.free _ fh u.oh)
    u.wh.symm th tw tc
  apply finish_labels u gg r cl le tx tw tt
  intro q fq
  rcases eq q fq with rfl|rfl|rfl|rfl
  · exact ia.1
  · exact tb
  · exact tc
  · exact td

def Exceptional (G : SimpleGraph V) (O : V → Prop) (F : Finset V) (v x h t : V) :=
  G.Adj x t ∧ (∀ p, Sees G F p → ¬ O p) ∧
  ∃ a ∈ F, ∀ T : V → Prop, Closed G T → (∀ p ∈ hood G F, O p → T p) →
    Interior G T h → Interior G T a → Fixed G F v x T

theorem repair (openCase : ¬ Fixed G F v x (Advance G O {t})) :
    (∃ a ∈ F, Fixed G F v x (Advance G O {a})) ∨ Exceptional G O F v x h t := by
  let T := Advance G O {t}
  have j := red_ready u r s
  obtain ⟨a,b,pt⟩ := u.pair (p := t) (by simp)
  obtain ⟨c,d,pw⟩ := u.pair (p := w) (by simp)
  obtain ⟨_,ha,hb,ab,at',bt⟩ := id pt
  obtain ⟨_,hc,hd,cd,cw,dw⟩ := id pw
  have ta : T a := (from_seed G O t).2 _ at'.symm
  have tb : T b := (from_seed G O t).2 _ bt.symm
  have only : ∀ q ∈ F, T q → q = a ∨ q = b := by
    intro q fq tq
    by_contra! n
    exact openCase (complete u g r j
      (all_of_three u g r s j ha hb fq ab n.1.symm n.2.symm ta tb tq))
  have hf : h ∉ F := fun fh => u.free _ fh u.oh
  have same' : T c ↔ T d := ⟨pair_force r j.cl pw hf u.wh.symm (j.le _ u.oh) j.tw,
    pair_force r j.cl (switch_pair pw) hf u.wh.symm (j.le _ u.oh) j.tw⟩
  have nc : ¬ T c := by
    intro tc
    rcases only _ hc tc with rfl|rfl <;> rcases only _ hd (same'.mp tc) with rfl|rfl
    · contradiction
    · exact u.wt (share g cd cw dw at' bt)
    · exact u.wt (share g cd cw dw bt at')
    · contradiction
  have nd : ¬ T d := fun td => nc (same'.mpr td)
  have eq : ∀ q ∈ F, q = a ∨ q = b ∨ q = c ∨ q = d := by
    have E : ({a,b,c,d} : Finset V) = F := by
      apply eq_of_subset_of_card_le
      · intro m hm; simp at hm; grind
      · rw [u.four,card_eq_four.mpr ⟨a,b,c,d,ab,by grind,by grind,by grind,by grind,cd,rfl⟩]
    simp [← E]
  have key : ∀ i ∈ F, ∀ l, Paired G F t i l → G.Adj i c →
      (∃ a ∈ F, Fixed G F v x (Advance G O {a})) ∨ Exceptional G O F v x h t := by
    intro i fi l il ic
    have eq' : ∀ q ∈ F, q = i ∨ q = l ∨ q = c ∨ q = d := by
      have ti : T i := (from_seed G O t).2 _ il.2.2.2.2.1.symm
      have tl : T l := (from_seed G O t).2 _ il.2.2.2.2.2.symm
      have := only _ fi ti
      have := only _ il.2.2.1 tl
      have := il.2.2.2.1
      intro q fq; have := eq q fq; grind
    rcases u.xt with e|⟨m,om,xm,tm⟩
    · right
      refine ⟨e,sealed u g r pt pw eq ta tb nc nd j.cl j.le s,i,fi,?_⟩
      intro U cl le ih ii
      apply pair_finish u r il pw ic eq' cl (fun q m => le q (in_hood.mpr m)) ih.1 _ ii (ih.2 _ u.xh.symm) (ih.2 _ u.wh.symm) g
      intro p tp op
      have np := u.free _ il.2.1
      have nl := u.free _ il.2.2.1
      have nx := u.nx
      rcases full r e.symm il.2.2.2.2.1.symm il.2.2.2.2.2.symm
        (fun a => u.xf (a.symm ▸ fi)) (fun a => u.xf (a.symm ▸ il.2.2.1)) il.2.2.2.1 p tp with q|q|q <;> grind
    · left
      have cl := (advance_sound r s {i}).1
      have ii := from_seed G O i
      have tx := (port_blue r s cl (old _) u.nt u.nx tm xm om).mp (ii.2 _ il.2.2.2.2.1)
      have tw := (port_blue r s cl (old _) u.nx u.nw u.xh u.wh u.oh).mp tx
      exact ⟨i,fi,pair_finish u r il pw ic eq' cl (fun q _ => old _ q) (old _ _ u.oh) (fun q _ => old _ q) ii tx tw g⟩
  rcases direct_of_two u g r s j ha hb hc ab ta tb nc with ac|bc
  · exact key _ ha b pt ac
  exact key _ hb a (switch_pair pt) bc

end PD
