module
public import Power.Fort
public import Power.Strategy
@[expose] public section

/-!
Translate each actual edge or port to a pair of arms. The two arms use the
same flag, but a direct edge points to the opposite label at either end.
Distinct indices let the proof charge the unobserved ports without duplication.
-/
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

variable {F : Finset V} {a b c d p q : V} {O T : V → Prop}

def Arm (G : SimpleGraph V) (F : Finset V) (T : V → Prop) (a b : V) (u : Prop) : Prop :=
  ∃ p, Leg G F a b p ∧ (T a → (u ↔ T p))

theorem arms (g : High G) (h : Wire G F a b p) :
    Arm G F T a b (Flag G T a b p) ∧ Arm G F T b a (Flag G T a b p) := by
  rcases h.kind g with ⟨e,rfl⟩ | ⟨ne,np,ap,bp⟩
  · exact ⟨⟨b,⟨e,.inl rfl⟩,fun ta => by simp [Flag,e,ta]⟩,
      ⟨p,⟨e.symm,.inl rfl⟩,fun tb => by simp [Flag,e,tb]⟩⟩
  · exact ⟨⟨p,⟨ap,.inr ⟨np,bp.symm⟩⟩,fun _ => by simp [Flag,ne]⟩,
      ⟨p,⟨bp,.inr ⟨np,ap.symm⟩⟩,fun _ => by simp [Flag,ne]⟩⟩

theorem arm_star [DecidableEq V] (g : High G) (r : Cubic G) (f : Fort G F)
    (k : F.card = 4) (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (cl : Closed G T) {u v w : Prop} (i : Arm G F T a b u) (j : Arm G F T a c v)
    (l : Arm G F T a d w) : Star (T a) u v w := by
  obtain ⟨p,ip,ep⟩ := i
  obtain ⟨q,iq,eq⟩ := j
  obtain ⟨s,is',es⟩ := l
  have inj := (leg_bijective g r f k ha).2
  have pq : p ≠ q := by rintro rfl; exact bc (inj b hb ab c hc ac p ip iq)
  have ps : p ≠ s := by rintro rfl; exact bd (inj b hb ab d hd ad p ip is')
  have qs : q ≠ s := by rintro rfl; exact cd (inj c hc ac d hd ad q iq is')
  exact ⟨fun h x y => (es h).mpr ((inside r cl h ip.1 iq.1 pq ((ep h).mp x)
    ((eq h).mp y)).2 s is'.1), fun h x y => (eq h).mpr ((inside r cl h ip.1 is'.1 ps
    ((ep h).mp x) ((es h).mp y)).2 q iq.1), fun h x y => (ep h).mpr ((inside r cl h
    iq.1 is'.1 qs ((eq h).mp x) ((es h).mp y)).2 p ip.1)⟩

theorem wire_status (g : High G) (r : Cubic G) (s : Sound G O) (cl : Closed G T)
    (le : ∀ x, O x → T x) (na : ¬ O a) (nb : ¬ O b) (h : Wire G F a b p) :
    Status (G.Adj a b) (O p) (T a) (T b) (Flag G T a b p) := by
  rcases h.kind g with ⟨e,rfl⟩ | ⟨ne,_,ap,bp⟩
  · simp [Status,Flag,e,na]
  · exact ⟨fun e => (ne e).elim, fun op => ⟨by simpa [Flag,ne] using le p op,
      port_blue r s cl le na nb ap bp op⟩⟩

def Move (G : SimpleGraph V) (O : V → Prop) (a x : V) : Prop :=
  Seen G (fun y => O y ∨ y = a ∨ G.Adj a y) x

theorem seed_flag (g : High G) (h : Wire G F a b p) (O : V → Prop) :
    Flag G (Move G O a) a b p ∧ Flag G (Move G O b) a b p := by
  rcases h.kind g with ⟨e,rfl⟩ | ⟨ne,_,ap,bp⟩
  · simp only [Flag,dite_eq_left e]
    exact ⟨⟨.start (.inr (.inl rfl)), .start (.inr (.inr e))⟩,
      ⟨.start (.inr (.inr e.symm)), .start (.inr (.inl rfl))⟩⟩
  · simp only [Flag,dite_eq_right ne]
    exact ⟨.start (.inr (.inr ap)),.start (.inr (.inr bp))⟩

theorem port_seed (g : High G) (h : Wire G F a b p) (ne : ¬ G.Adj a b)
    (O : V → Prop) : Flag G (Move G O p) a b p ∧ Move G O p a ∧ Move G O p b := by
  obtain ⟨_,_,ap,bp⟩ := (h.kind g).resolve_left (fun t => ne t.1)
  simp only [Flag,dite_eq_right ne]
  exact ⟨.start (.inr (.inl rfl)),.start (.inr (.inr ap.symm)),.start (.inr (.inr bp.symm))⟩

open scoped Classical in
noncomputable def missing (G : SimpleGraph V) (F : Finset V) (O : V → Prop) [Fintype V] :
    Finset V := univ.filter fun p => p ∉ F ∧ (∃ a ∈ F, G.Adj a p) ∧ ¬ O p

theorem finished (r : Cubic G) (g : High G) (f : Fort G F)
    (cl : Closed G T)
    (lab : ∀ a ∈ F, T a)
    (links : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∃ p, Wire G F a b p ∧ Flag G T a b p) :
    ∀ p, Sees G F p → Interior G T p := by
  have ports : ∀ p, p ∉ F → ∀ a ∈ F, G.Adj a p → Interior G T p := by
    intro p np a ha ap
    obtain ⟨b,hb,ne,pb⟩ := f.2 p np a ha ap.symm
    obtain ⟨q,w,t⟩ := links a ha b hb ne.symm
    have n : ¬ G.Adj a b := fun e => g.1 _ _ _ ap pb e.symm
    obtain ⟨_,nq,aq,bq⟩ := (w.kind g).resolve_left (fun e => n e.1)
    have eq := unique_leg (F := F) g ne.symm (p := p) (q := q)
      ⟨ap,.inr ⟨np,pb⟩⟩ ⟨aq,.inr ⟨nq,bq.symm⟩⟩
    subst q
    exact inside r cl (by simpa [Flag,n] using t) ap.symm pb ne.symm (lab _ ha) (lab _ hb)
  intro p h
  by_cases hp : p ∈ F
  · refine ⟨lab _ hp, fun y e => ?_⟩
    by_cases hy : y ∈ F
    · exact lab _ hy
    exact (ports y hy p hp e).1
  obtain ⟨a,ha,ap⟩ := h.resolve_left hp
  exact ports p hp a ha ap

theorem wire_miss [Fintype V] (g : High G) (ha : a ∈ F) (h : Wire G F a b p) :
    p ∈ missing G F O ↔ ¬(G.Adj a b ∨ O p) := by
  classical
  rcases h.kind g with ⟨e,rfl⟩ | ⟨ne,np,ap,_⟩
  · simp [missing,e,ha]
  · simp [missing,ne,np,show ∃ x ∈ F, G.Adj x p from ⟨a,ha,ap⟩]

theorem wire_flip (g : High G) (w : Wire G F a b p) (t : Flag G T a b p) :
    ∃ q, Wire G F b a q ∧ Flag G T b a q := by
  rcases w.kind g with ⟨e,rfl⟩ | ⟨ne,np,ap,bp⟩
  · exact ⟨b,.inl ⟨e.symm,rfl⟩,by simpa [Flag,e.symm,and_comm] using
      (show T p ∧ T b by simpa [Flag,e] using t)⟩
  · have n : ¬ G.Adj b a := fun e => ne e.symm
    exact ⟨p,.inr ⟨np,bp,ap⟩,by simpa [Flag,n] using
      (show T p by simpa [Flag,ne] using t)⟩

theorem port_ok (g : High G) (ha : a ∈ F) (w : Wire G F a b p) (n : ¬ G.Adj a b) :
    Sees G F p := by
  obtain ⟨_,_,ap,_⟩ := (w.kind g).resolve_left (fun h => n h.1)
  exact .inr ⟨a,ha,ap⟩

def Independent (G : SimpleGraph V) (F : Finset V) :=
  ∀ a ∈ F, ∀ b ∈ F, ¬ G.Adj a b

set_option maxHeartbeats 1600000 in
theorem finish [Fintype V] [DecidableEq V] (g : High G) (r : Cubic G) (s : Sound G O)
    (f : Fort G F) (k : F.card = 4) (un : ∀ a ∈ F, ¬ O a)
    (lim : (missing G F O).card ≤ 3 ∨ (Independent G F ∧ (missing G F O).card = 4)) :
    ∃ t, Sees G F t ∧ ¬ O t ∧ ∀ p, Sees G F p → Interior G (Move G O t) p := by
  classical
  obtain ⟨a,b,c,d,nab,nac,nad,nbc,nbd,ncd,eq⟩ := card_eq_four.mp k
  have ha : a ∈ F := by simp [eq]
  have na := un a ha
  have hb : b ∈ F := by simp [eq]
  have nb := un b hb
  have hc : c ∈ F := by simp [eq]
  have nc := un c hc
  have hd : d ∈ F := by simp [eq]
  have nd := un d hd
  obtain ⟨u,hu⟩ := make_wire g r f k ha hb nab
  obtain ⟨v,hv⟩ := make_wire g r f k ha hc nac
  obtain ⟨w,hw⟩ := make_wire g r f k ha hd nad
  obtain ⟨x,hx⟩ := make_wire g r f k hb hc nbc
  obtain ⟨y,hy⟩ := make_wire g r f k hb hd nbd
  obtain ⟨z,hz⟩ := make_wire g r f k hc hd ncd
  have nuv := wire_distinct g r f k ha hb ha hc nab
    (.inr ⟨nac.symm,nbc.symm⟩) hu hv
  have nuw := wire_distinct g r f k ha hb ha hd nab
    (.inr ⟨nad.symm,nbd.symm⟩) hu hw
  have nux := wire_distinct g r f k ha hb hb hc nab
    (.inr ⟨nac.symm,nbc.symm⟩) hu hx
  have nuy := wire_distinct g r f k ha hb hb hd nab
    (.inr ⟨nad.symm,nbd.symm⟩) hu hy
  have nuz := wire_distinct g r f k ha hb hc hd nab
    (.inl ⟨nac.symm,nbc.symm⟩) hu hz
  have nvw := wire_distinct g r f k ha hc ha hd nac
    (.inr ⟨nad.symm,ncd.symm⟩) hv hw
  have nvx := wire_distinct g r f k ha hc hb hc nac
    (.inl ⟨nab.symm,nbc⟩) hv hx
  have nvy := wire_distinct g r f k ha hc hb hd nac
    (.inl ⟨nab.symm,nbc⟩) hv hy
  have nvz := wire_distinct g r f k ha hc hc hd nac
    (.inr ⟨nad.symm,ncd.symm⟩) hv hz
  have nwx := wire_distinct g r f k ha hd hb hc nad
    (.inl ⟨nab.symm,nbd⟩) hw hx
  have nwy := wire_distinct g r f k ha hd hb hd nad
    (.inl ⟨nab.symm,nbd⟩) hw hy
  have nwz := wire_distinct g r f k ha hd hc hd nad
    (.inl ⟨nac.symm,ncd⟩) hw hz
  have nxy := wire_distinct g r f k hb hc hb hd nbc
    (.inr ⟨nbd.symm,ncd.symm⟩) hx hy
  have nxz := wire_distinct g r f k hb hc hc hd nbc
    (.inr ⟨nbd.symm,ncd.symm⟩) hx hz
  have nyz := wire_distinct g r f k hb hd hc hd nbd
    (.inl ⟨nbc.symm,ncd⟩) hy hz
  have cnt : (({u,v,w,x,y,z} : Finset V).filter (fun j => j ∈ missing G F O)).card ≤
      (missing G F O).card := card_le_card (fun _ h => (mem_filter.mp h).2)
  rw [card_filter] at cnt
  simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, not_false_eq_true,
    nuv, nuw, nux, nuy, nuz, nvw, nvx, nvy, nvz, nwx, nwy, nwz, nxy, nxz, nyz, or_self] at cnt
  simp only [wire_miss g ha hu,
    wire_miss g ha hv,
    wire_miss g ha hw,
    wire_miss g hb hx,
    wire_miss g hb hy,
    wire_miss g hc hz, ite_not] at cnt
  have bound : ((if G.Adj a b ∨ O u then 0 else 1) + (if G.Adj a c ∨ O v then 0 else 1) + (if G.Adj a d ∨ O w then 0 else 1) + (if G.Adj b c ∨ O x then 0 else 1) + (if G.Adj b d ∨ O y then 0 else 1) + (if G.Adj c d ∨ O z then 0 else 1) : ℕ) ≤
      if G.Adj a b ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d ∨ G.Adj c d then 3 else 4 := by
    by_cases h : G.Adj a b ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d ∨ G.Adj c d
    · rw [ite_eq_left h]
      rcases lim with lim | ⟨ind,_⟩
      · omega
      · rcases h with e | e | e | e | e | e
        · exact (ind _ ha _ hb e).elim
        · exact (ind _ ha _ hc e).elim
        · exact (ind _ ha _ hd e).elim
        · exact (ind _ hb _ hc e).elim
        · exact (ind _ hb _ hd e).elim
        · exact (ind _ hc _ hd e).elim
    · rw [ite_eq_right h]
      rcases lim with lim | ⟨_,lim⟩ <;> omega
  have choose := strategy (G.Adj a b) (G.Adj a c) (G.Adj a d) (G.Adj b c) (G.Adj b d) (G.Adj c d)
    (O u) (O v) (O w) (O x) (O y) (O z)
    (fun h => matching g r f k ha hb hc nbc h.1 h.2)
    (fun h => matching g r f k ha hb hd nbd h.1 h.2)
    (fun h => matching g r f k hb ha hc nac h.1.symm h.2)
    (fun h => matching g r f k hb ha hd nad h.1.symm h.2)
    (fun h => matching g r f k ha hc hd ncd h.1 h.2)
    (fun h => matching g r f k hc ha hb nab h.1.symm h.2.symm)
    (fun h => matching g r f k hc ha hd nad h.1.symm h.2)
    (fun h => matching g r f k hd ha hb nab h.1.symm h.2.symm)
    (fun h => matching g r f k hd ha hc nac h.1.symm h.2.symm)
    (fun h => matching g r f k hb hc hd ncd h.1 h.2)
    (fun h => matching g r f k hc hb hd nbd h.1.symm h.2)
    (fun h => matching g r f k hd hb hc nbc h.1.symm h.2.symm)
    (fun h => na (by rw [← ((hu.kind g).resolve_right (fun l => l.1 h.1)).2]; exact h.2))
    (fun h => na (by rw [← ((hv.kind g).resolve_right (fun l => l.1 h.1)).2]; exact h.2))
    (fun h => na (by rw [← ((hw.kind g).resolve_right (fun l => l.1 h.1)).2]; exact h.2))
    (fun h => nb (by rw [← ((hx.kind g).resolve_right (fun l => l.1 h.1)).2]; exact h.2))
    (fun h => nb (by rw [← ((hy.kind g).resolve_right (fun l => l.1 h.1)).2]; exact h.2))
    (fun h => nc (by rw [← ((hz.kind g).resolve_right (fun l => l.1 h.1)).2]; exact h.2))
    bound
  have run : ∀ (t : V) (init : Prop → Prop → Prop → Prop → Prop → Prop → Prop → Prop → Prop → Prop → Prop),
      Success (G.Adj a b) (G.Adj a c) (G.Adj a d) (G.Adj b c) (G.Adj b d) (G.Adj c d)
        (O u) (O v) (O w) (O x) (O y) (O z) init →
      init (Move G O t a) (Move G O t b) (Move G O t c) (Move G O t d)
        (Flag G (Move G O t) a b u)
        (Flag G (Move G O t) a c v)
        (Flag G (Move G O t) a d w)
        (Flag G (Move G O t) b c x)
        (Flag G (Move G O t) b d y)
        (Flag G (Move G O t) c d z) →
      ∀ p, Sees G F p → Interior G (Move G O t) p := by
    intro t init ok start
    have cl : Closed G (Move G O t) := seen_closed _ _
    have le : ∀ j, O j → Move G O t j := fun _ h => .start (.inl h)
    obtain ⟨ta,tb,tc,td,tu,tv,tw,tx,ty,tz⟩ := ok _ _ _ _ _ _ _ _ _ _
      (wire_status g r s cl le na nb hu)
      (wire_status g r s cl le na nc hv)
      (wire_status g r s cl le na nd hw)
      (wire_status g r s cl le nb nc hx)
      (wire_status g r s cl le nb nd hy)
      (wire_status g r s cl le nc nd hz)
      (arm_star g r f k ha hb hc hd nab nac nad nbc nbd ncd cl
        (arms g hu).1 (arms g hv).1 (arms g hw).1)
      (arm_star g r f k hb ha hc hd nab.symm nbc nbd nac nad ncd cl
        (arms g hu).2 (arms g hx).1 (arms g hy).1)
      (arm_star g r f k hc ha hb hd nac.symm nbc.symm ncd nab nad nbd cl
        (arms g hv).2 (arms g hx).2 (arms g hz).1)
      (arm_star g r f k hd ha hb hc nad.symm nbd.symm ncd.symm nab nac nbc cl
        (arms g hw).2 (arms g hy).2 (arms g hz).2)
      start
    apply finished r g f cl
    · simp [eq,ta,tb,tc,td]
    · intro i hi j hj ne
      rw [eq] at hi hj
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
      · exact (ne rfl).elim
      · exact ⟨_,hu,tu⟩
      · exact ⟨_,hv,tv⟩
      · exact ⟨_,hw,tw⟩
      · exact wire_flip g hu tu
      · exact (ne rfl).elim
      · exact ⟨_,hx,tx⟩
      · exact ⟨_,hy,ty⟩
      · exact wire_flip g hv tv
      · exact wire_flip g hx tx
      · exact (ne rfl).elim
      · exact ⟨_,hz,tz⟩
      · exact wire_flip g hw tw
      · exact wire_flip g hy ty
      · exact wire_flip g hz tz
      · exact (ne rfl).elim
  rcases choose with h | h | h | h | ⟨n,no,h⟩ | ⟨n,no,h⟩ | ⟨n,no,h⟩ | ⟨n,no,h⟩ | ⟨n,no,h⟩ | ⟨n,no,h⟩
  · exact ⟨a,.inl ha,na,run a ata h
      ⟨.start (.inr (.inl rfl)),(seed_flag g hu O).1,(seed_flag g hv O).1,(seed_flag g hw O).1⟩⟩
  · exact ⟨b,.inl hb,nb,run b atb h
      ⟨.start (.inr (.inl rfl)),(seed_flag g hu O).2,(seed_flag g hx O).1,(seed_flag g hy O).1⟩⟩
  · exact ⟨c,.inl hc,nc,run c atc h
      ⟨.start (.inr (.inl rfl)),(seed_flag g hv O).2,(seed_flag g hx O).2,(seed_flag g hz O).1⟩⟩
  · exact ⟨d,.inl hd,nd,run d atd h
      ⟨.start (.inr (.inl rfl)),(seed_flag g hw O).2,(seed_flag g hy O).2,(seed_flag g hz O).2⟩⟩
  · exact ⟨u,port_ok g ha hu n,no,run u atu h (port_seed g hu n O)⟩
  · exact ⟨v,port_ok g ha hv n,no,run v atv h (port_seed g hv n O)⟩
  · exact ⟨w,port_ok g ha hw n,no,run w atw h (port_seed g hw n O)⟩
  · exact ⟨x,port_ok g hb hx n,no,run x atx h (port_seed g hx n O)⟩
  · exact ⟨y,port_ok g hb hy n,no,run y aty h (port_seed g hy n O)⟩
  · exact ⟨z,port_ok g hc hz n,no,run z atz h (port_seed g hz n O)⟩

end PD
