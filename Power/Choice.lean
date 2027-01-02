module
public import Power.Gain
@[expose] public section

/-!
Separate the all-touched case from the case with an untouched vertex. A failed
six-vertex trial supplies exactly the four missing ports of a critical frame.
-/
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

open scoped Classical
variable {O T : V → Prop} {D S A B K Z P : Finset V} {a b c p : V}

variable {v x h y z w t : V}
def Touched (G : SimpleGraph V) (O : V → Prop) (x : V) :=
  ∃ h, O h ∧ G.Adj x h

theorem find_border (conn : G.Connected) (reg : Region G O D) (some : ∃ x, O x)
    (hv : v ∈ D) (nv : ¬ Touched G O v) :
    ∃ v ∈ D, ¬ Touched G O v ∧ ∃ x, G.Adj v x ∧ Touched G O x := by
  by_contra bad
  obtain ⟨y,oy⟩ := some
  have inv : ∀ a, G.Reachable v a → a ∈ D ∧ ¬ Touched G O a := by
    intro a reach
    rw [SimpleGraph.reachable_iff_reflTransGen] at reach
    induction reach with
    | refl => exact ⟨hv,nv⟩
    | @tail i j _ e ih =>
      have nj : ¬ O j := fun o => ih.2 ⟨j,o,e⟩
      exact ⟨reg.stay i ih.1 j (black (reg.free i ih.1) nj e),
        fun tj => bad ⟨i,ih.1,ih.2,j,e,tj⟩⟩
  exact reg.free y (inv _ (conn.preconnected v y)).1 oy

theorem third (r : Cubic G) (_ab : G.Adj a b) (_ac : G.Adj a c) (bc : b ≠ c) :
    ∃ t, G.Adj a t ∧ b ≠ t ∧ c ≠ t := by
  obtain ⟨N,n,m⟩ := r a
  by_contra bad
  have sub : N ⊆ {b,c} := by
    intro j hj
    by_contra nj
    simp at nj
    exact bad ⟨j,(m _).mp hj,Ne.symm nj.1,Ne.symm nj.2⟩
  have := card_le_card sub
  simp [n,bc] at this

theorem triple (r : Cubic G) (v : V) :
    ∃ x y z, G.Adj v x ∧ G.Adj v y ∧ G.Adj v z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨N,n,e⟩ := r v
  obtain ⟨x,y,z,a,b,c,eq⟩ := card_eq_three.mp n
  exact ⟨x,y,z,(e _).mp (by simp [eq]),(e _).mp (by simp [eq]),
    (e _).mp (by simp [eq]),a,b,c⟩

theorem all_touched [Fintype V] (g : High G) (r : Cubic G) (s : Sound G O)
    (reg : Region G O D) (hard : Hard G O D) (live : D.Nonempty)
    (all : ∀ a ∈ D, Touched G O a) : ∃ a ∈ D, Normal G O D a := by
  by_cases pair : ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D, G.Adj a b ∧ G.Adj a c ∧ b ≠ c
  · obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := pair
    have ia := from_seed G O a
    have cl := (advance_sound r s {a}).1
    have adj : ∀ b ∈ D, G.Adj a b → Interior G (Advance G O {a}) b := by
      intro j hj aj
      obtain ⟨p,op,jp⟩ := all _ hj
      have na := reg.free _ ha
      exact inside r cl (ia.2 _ aj) aj.symm jp (by grind) ia.1 (old _ _ op)
    have sub : ({a,b,c} : Finset V) ⊆ insideSet G D (Advance G O {a}) := by
      intro i m
      simp at m
      rcases m with rfl|rfl|rfl
      · exact in_inside.mpr ⟨ha,ia⟩
      · exact in_inside.mpr ⟨hb,adj _ hb ab⟩
      exact in_inside.mpr ⟨hc,adj _ hc ac⟩
    exact ⟨a,ha,three_normal g r s reg hard ha
      (by simpa [ab.ne,ac.ne,bc] using card_le_card sub)⟩
  obtain ⟨a,ha⟩ := live
  have cl := (advance_sound r s {a}).1
  refine ⟨a,ha,three_normal g r s reg hard ha ?_⟩
  apply le_trans (show 3 ≤ (gain D (Advance G O {a})).card from
    le_trans (by decide) (at_least_four g r s reg ha))
  apply card_le_card
  intro b m
  obtain ⟨hb,tb⟩ := in_gain.mp m
  refine in_inside.mpr ⟨hb,tb,?_⟩
  intro c bc
  by_contra nc
  obtain ⟨j,jb,ne,nj⟩ := other cl tb bc.symm nc
  have dc := reg.stay _ hb c (black (reg.free _ hb) (fun h => nc (old _ _ h)) bc)
  have dj := reg.stay _ hb j (black (reg.free _ hb) (fun h => nj (old _ _ h)) jb.symm)
  exact pair ⟨b,hb,j,dj,c,dc,jb.symm,bc,ne⟩

theorem target_ne (g : High G) (vx : G.Adj v x) (vy : G.Adj v y) (xy : x ≠ y)
    (xh : G.Adj x h) (vh : v ≠ h) (wh : G.Adj w h) : y ≠ w := by
  rintro rfl
  exact vh ((g.2 _ _ _ _ vx xh wh.symm vy.symm).resolve_right xy)

theorem build_frame (g : High G) (r : Cubic G) (s : Sound G O)
    (reg : Region G O D) (hv : v ∈ D) (nv : ¬ Touched G O v)
    (vx : G.Adj v x) (touch : Touched G O x) :
    ∃ h y z w t, Frame G O v x h y z w t ∧ ¬ O y ∧ ¬ O z := by
  obtain ⟨h,oh,xh⟩ := touch
  have ov := reg.free _ hv
  have ox : ¬ O x := fun o => nv ⟨x,o,vx⟩
  have vh : v ≠ h := by grind
  obtain ⟨w,wh,wx,nw⟩ := other s.1 oh xh ox
  obtain ⟨y,vy,xy⟩ := show ∃ y, G.Adj v y ∧ x ≠ y from by
    obtain ⟨i,j,k,vi,vj,_,ij,_,_⟩ := triple r v
    by_cases e : x = i
    · exact ⟨j,vj,e.symm ▸ ij⟩
    exact ⟨i,vi,e⟩
  obtain ⟨z,vz,xz,yz⟩ := third r vx vy xy
  have ny : ¬ O y := fun o => nv ⟨y,o,vy⟩
  have nz : ¬ O z := fun o => nv ⟨z,o,vz⟩
  have vw : v ≠ w := fun e => nv ⟨h,oh,e.symm ▸ wh⟩
  have yw := target_ne g vx vy xy xh vh wh
  have zw := target_ne g vx vz xz xh vh wh
  obtain ⟨p,xp,vp,hp⟩ := third r vx.symm xh vh
  by_cases op : O p
  · obtain ⟨t,tp,tx,nt⟩ := other s.1 op xp ox
    have wt : w ≠ t := by
      rintro rfl
      exact hp (share g wx wh xh tp xp)
    exact ⟨h,y,z,w,t,⟨oh,ov,ox,nw,nt,vx,vy,vz,xh,wh,.inr ⟨p,op,xp,tp⟩,
      xy,xz,wx.symm,tx.symm,yz,yw,target_ne g vx vy xy xp vp tp,zw,
      target_ne g vx vz xz xp vp tp,wt,vw,fun e => nv ⟨p,op,e.symm ▸ tp⟩⟩,ny,nz⟩
  have yp : y ≠ p := by rintro rfl; exact g.1 _ _ _ vx xp vy.symm
  have zp : z ≠ p := by rintro rfl; exact g.1 _ _ _ vx xp vz.symm
  have wp : w ≠ p := by rintro rfl; exact g.1 _ _ _ xh wh.symm xp.symm
  exact ⟨h,y,z,w,p,⟨oh,ov,ox,nw,op,vx,vy,vz,xh,wh,.inl xp,xy,xz,wx.symm,
    xp.ne,yz,yw,yp,zw,zp,wp,vw,vp⟩,ny,nz⟩

theorem trial (r : Cubic G) (s : Sound G O) (reg : Region G O D) (hv : v ∈ D)
    (l : Frame G O v x h y z w t) (ny : ¬ O y) (nz : ¬ O z) :
    let T := Advance G O {v}
    let P := ({y,z,w,t} : Finset V)
    insert v (insert x P) ⊆ gain D T ∧ Interior G T v ∧ Interior G T x := by
  have cl := (advance_sound r s {v}).1
  have iv := from_seed G O v
  have tx := iv.2 _ l.vx
  have ix := inside r cl tx l.vx.symm l.xh (by have := l.oh; have := l.nv; grind)
    iv.1 (old _ _ l.oh)
  have tw := (port_blue r s cl (old _) l.nx l.nw l.xh l.wh l.oh).mp tx
  have tt : Advance G O {v} t := by
    rcases l.xt with xt|⟨p,op,xp,tp⟩
    · exact ix.2 _ xt
    exact (port_blue r s cl (old _) l.nx l.nt xp tp op).mp tx
  have back : ∀ a, ¬ O a → Advance G O {v} a → a ∈ gain D (Advance G O {v}) :=
    fun _ n m => in_gain.mpr ⟨backtrace s (singleton_subset_iff.mpr hv) reg m n,m⟩
  refine ⟨?_,iv,ix⟩
  intro j hj
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  · exact back _ l.nv iv.1
  · exact back _ l.nx tx
  · exact back _ ny (iv.2 _ l.vy)
  · exact back _ nz (iv.2 _ l.vz)
  · exact back _ l.nw tw
  exact back _ l.nt tt

variable [Fintype V] {F : Finset V}

theorem critical_case (reg : Region G O D) (hard : Hard G O D)
    (l : Frame G O v x h y z w t)
    (eq : gain D T = {v,x,y,z,w,t}) (iv : Interior G T v) (ix : Interior G T x)
    (sub : F ⊆ rest D T) (f : Fort G F) (k : F.card = 4) (zero : (missing G F T).card = 0) :
    Critical G O F v x h y z w t := by
  have fd : F ⊆ D := fun _ m => (in_rest.mp (sub m)).1
  have free : ∀ a ∈ F, ¬ O a := fun _ i => reg.free _ (fd i)
  refine ⟨l,f,k,free,fun m => (in_rest.mp (sub m)).2 iv.1,
    fun m => (in_rest.mp (sub m)).2 ix.1,?_⟩
  apply eq_of_subset_of_card_le
  · intro j m
    obtain ⟨_,n,e,o⟩ := mem_filter.mp m
    have tj : T j := by
      by_contra nt
      have u : j ∈ missing G F T := mem_filter.mpr ⟨mem_univ _,n,e,nt⟩
      simp [card_eq_zero.mp zero] at u
    have hj := in_hood.mpr (show Sees G F j from .inr e)
    have dj := hood_sub reg fd (in_rest.mpr ⟨hj,o⟩)
    have all := in_gain.mpr (show j ∈ D ∧ T j from ⟨dj,tj⟩)
    rw [eq,mem_insert,mem_insert] at all
    exact (all.resolve_left (fun h => no_overlap sub iv (h ▸ hj))).resolve_left
      (fun h => no_overlap sub ix (h ▸ hj))
  rw [card_eq_four.mpr ⟨y,z,w,t,l.yz,l.yw,l.yt,l.zw,l.zt,l.wt,rfl⟩]
  exact hard F fd f k

theorem fixed_normal (g : High G) (r : Cubic G) (s : Sound G O) (reg : Region G O D)
    (hard : Hard G O D) (u : Critical G O F v x h y z w t) (sub : F ⊆ D)
    (ha : a ∈ D) (ok : Fixed G F v x (Advance G O {a})) :
    Normal G O D a := by
  let T := Advance G O {a}
  have many : F ⊆ insideSet G D T :=
    fun i m => in_inside.mpr ⟨sub m,ok.2.2 i (.inl m)⟩
  have k := card_le_card many
  rw [u.four] at k
  exact three_normal g r s reg hard ha (by change 3 ≤ (insideSet G D T).card; omega)

theorem frame_step {I : V → Prop} {L : Finset V}
    (g : High G) (r : Cubic G) (s : Sound G O) (reg : Region G O D)
    (hard : Hard G O D) (si : Sound G I) (c : Component G I L)
    (dl : D ⊆ L) (hv : v ∈ D)
    (l : Frame G O v x h y z w t) (ny : ¬ O y) (nz : ¬ O z) :
    Splits G I L ∨ ∃ a ∈ D, Normal G O D a := by
  let T := Advance G O {v}
  let K := gain D T
  let U : Finset V := {v,x,y,z,w,t}
  obtain ⟨sub,iv,ix⟩ := trial r s reg hv l ny nz
  have uk : U ⊆ K := sub
  have ud : U ⊆ D := fun _ m => (in_gain.mp (uk m)).1
  have six : U.card = 6 := by
    simp [U,l.vx.ne,l.vy.ne,l.vz.ne,l.vw,l.vt,l.xy,l.xz,l.xw,l.xnt,
      l.yz,l.yw,l.yt,l.zw,l.zt,l.wt]
  have hx := ud (show x ∈ U by simp [U])
  have two : 2 ≤ (insideSet G D T).card := by
    have b : ({v,x} : Finset V) ⊆ insideSet G D T := by
      intro j m
      simp at m
      rcases m with rfl|rfl
      · exact in_inside.mpr ⟨hv,iv⟩
      exact in_inside.mpr ⟨hx,ix⟩
    simpa [l.vx.ne] using card_le_card b
  by_cases safe : K.card = 6 → Safe G T D
  · exact .inr ⟨v,hv,⟨six ▸ card_le_card uk,two,safe⟩⟩
  unfold Safe at safe
  push Not at safe
  obtain ⟨ks,F,fd,f,fk,zero⟩ := safe
  have eq := (eq_of_subset_of_card_le uk (le_of_eq (ks.trans six.symm))).symm
  have u := critical_case reg hard l eq iv ix fd f fk zero
  have subF : F ⊆ D := fun _ m => (in_rest.mp (fd m)).1
  have good : ∀ a ∈ D, Fixed G F v x (Advance G O {a}) → ∃ b ∈ D, Normal G O D b :=
    fun a ha ok => ⟨a,ha,fixed_normal g r s reg hard u subF ha ok⟩
  by_cases ok : Fixed G F v x (Advance G O {t})
  · exact .inr (good t (ud (by simp [U])) ok)
  rcases repair u g r s ok with ⟨a,fa,fix⟩|ex
  · exact .inr (good a (subF fa) fix)
  left
  apply exceptional_bound g r si c u ex
  apply Subset.trans _ dl
  apply insert_subset hv (insert_subset hx ?_)
  intro p mp
  exact hood_sub reg subF (in_rest.mpr ⟨mp,ex.2.1 _ (in_hood.mp mp)⟩)

end PD
