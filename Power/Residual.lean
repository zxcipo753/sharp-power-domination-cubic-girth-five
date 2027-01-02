module
public import Power.Finish
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

/-!
R retains black incidences and replaces each observed boundary vertex by a blue
edge. Regions are unions of residual components. Minimal nonempty regions agree
with reachability classes, as proved in PD.component_iff.
-/
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

open scoped Classical
variable {O T : V → Prop} {D S A B : Finset V} {a b c p : V}

def R (G : SimpleGraph V) (O : V → Prop) (a b : V) : Prop :=
  ¬ O a ∧ ¬ O b ∧ a ≠ b ∧ (G.Adj a b ∨ ∃ p, O p ∧ G.Adj a p ∧ G.Adj b p)

theorem R.rev (e : R G O a b) : R G O b a := by
  refine ⟨e.2.1,e.1,e.2.2.1.symm,?_⟩
  rcases e.2.2.2 with h | ⟨p,h,u,v⟩
  · exact .inl h.symm
  · exact .inr ⟨p,h,v,u⟩

theorem black (ha : ¬ O a) (hb : ¬ O b) (e : G.Adj a b) : R G O a b :=
  ⟨ha,hb,e.ne,.inl e⟩

structure Region (G : SimpleGraph V) (O : V → Prop) (D : Finset V) : Prop where
  free : ∀ x ∈ D, ¬ O x
  stay : ∀ x ∈ D, ∀ y, R G O x y → y ∈ D

structure Component (G : SimpleGraph V) (O : V → Prop) (D : Finset V) : Prop
    extends Region G O D where
  live : D.Nonempty
  minimal : ∀ A ⊆ D, A.Nonempty → Region G O A → D ⊆ A

def Advance (G : SimpleGraph V) (O : V → Prop) (S : Finset V) :=
  Seen G (fun x => O x ∨ Sees G S x)

def Solves (G : SimpleGraph V) (O : V → Prop) (D S : Finset V) : Prop :=
  S ⊆ D ∧ ∀ x ∈ D, Advance G O S x

def Bound (G : SimpleGraph V) (O : V → Prop) (D : Finset V) : Prop :=
  ∃ S, Solves G O D S ∧ 6*S.card ≤ D.card + 2

theorem other (cl : Closed G O) (op : O p) (ap : G.Adj a p) (na : ¬ O a) :
    ∃ b, G.Adj b p ∧ b ≠ a ∧ ¬ O b := by
  by_contra h
  exact na (cl p op a ap.symm (fun z e n => by
    by_contra nz; exact h ⟨z,e.symm,n,nz⟩))

theorem advance_sound (r : Cubic G) (s : Sound G O) (S : Finset V) :
    Sound G (Advance G O S) := by
  refine ⟨seen_closed _ _, ?_⟩
  intro x hx
  cases hx with
  | start h =>
    rcases h with o | t | ⟨y,hy,e⟩
    · obtain ⟨y,oy,e⟩ := s.2 x o
      exact ⟨y,.start (.inl oy),e⟩
    · obtain ⟨N,n,hN⟩ := r x
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < N.card by omega)
      have e := (hN y).mp hy
      exact ⟨y,.start (.inr (.inr ⟨x,t,e⟩)),e⟩
    · exact ⟨y,.start (.inr (.inl hy)),e.symm⟩
  | force h e _ => exact ⟨_,h,e.symm⟩

theorem old (S : Finset V) (x : V) (h : O x) : Advance G O S x := .start (.inl h)

theorem backtrace (s : Sound G O) (sub : S ⊆ D) (reg : Region G O D)
    {x : V} (hx : Advance G O S x) (nx : ¬ O x) : x ∈ D := by
  induction hx with
  | start h =>
    rcases h with o | t | ⟨y,hy,e⟩
    · contradiction
    · exact sub t
    · exact reg.stay y (sub hy) _ (black (reg.free _ (sub hy)) nx e)
  | @force p a _ e _ ih js =>
    by_cases op : O p
    · obtain ⟨b,bp,ne,nb⟩ := other s.1 op e.symm nx
      exact reg.stay b (js b bp.symm ne nb) a ⟨nb,nx,ne,.inr ⟨p,op,bp,e.symm⟩⟩
    exact reg.stay p (ih op) a (black op nx e)

theorem residual_degree (g : High G) (r : Cubic G) (s : Sound G O) (reg : Region G O D)
    (ha : a ∈ D) : (D.filter (R G O a)).card = 3 := by
  have na := reg.free a ha
  obtain ⟨N,n,e⟩ := r a
  have ex : ∀ p ∈ N, ∃ b, R G O a b ∧ (p = b ∨ O p ∧ G.Adj b p) := by
    intro p hp
    have ap := (e p).mp hp
    by_cases op : O p
    · obtain ⟨b,bp,ne,nb⟩ := other s.1 op ap na
      exact ⟨b,⟨na,nb,ne.symm,.inr ⟨p,op,ap,bp⟩⟩,.inr ⟨op,bp⟩⟩
    exact ⟨p,black na op ap,.inl rfl⟩
  choose! t rt way using ex
  have path : ∀ p ∈ N, Leg G ∅ a (t p) p := by
    intro p hp
    exact ⟨(e p).mp hp,(way p hp).imp_right fun h => ⟨by simp,h.2.symm⟩⟩
  have inj : Set.InjOn t N := by
    intro p hp q hq eq
    exact unique_leg g (rt p hp).2.2.1 (path p hp) (eq.symm ▸ path q hq : Leg G ∅ a (t p) q)
  suffices eq : N.image t = D.filter (R G O a) by
    rw [← eq,card_image_of_injOn inj,n]
  ext b
  rw [mem_image,mem_filter]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨reg.stay _ ha _ (rt p hp),rt p hp⟩
  rintro ⟨_,_,nb,ne,ab | ⟨p,op,ap,bp⟩⟩
  · have hb := (e b).mpr ab
    exact ⟨b,hb,((way b hb).resolve_right fun h => nb h.1).symm⟩
  have hp := (e p).mpr ap
  have nt := (rt p hp).2.1
  have tp := ((way p hp).resolve_left fun h => nt (h ▸ op)).2
  refine ⟨p,hp,?_⟩
  by_contra neq
  obtain ⟨z,oz,pz⟩ := s.2 p op
  rcases full r ap.symm bp.symm tp.symm ne (rt p hp).2.2.1 (Ne.symm neq) z pz with h|h|h
  · exact na (h ▸ oz)
  · exact nb (h ▸ oz)
  · exact nt (h ▸ oz)

theorem cross (r : Cubic G) (s : Sound G O) (cl : Closed G T)
    (le : ∀ x, O x → T x) (ta : T a) (nb : ¬ T b) (e : R G O a b) : G.Adj a b := by
  rcases e.2.2.2 with h|⟨p,op,ap,bp⟩
  · exact h
  exact (nb ((port_blue r s cl le e.1 e.2.1 ap bp op).mp ta)).elim

noncomputable def rest (D : Finset V) (T : V → Prop) := D.filter (fun x => ¬ T x)
noncomputable def gain (D : Finset V) (T : V → Prop) := D.filter T

@[simp] theorem in_rest {x : V} : x ∈ rest D T ↔ x ∈ D ∧ ¬ T x := mem_filter
@[simp] theorem in_gain {x : V} : x ∈ gain D T ↔ x ∈ D ∧ T x := mem_filter

theorem rest_region (s : Sound G O) (reg : Region G O D) (sub : S ⊆ D) :
    Region G (Advance G O S) (rest D (Advance G O S)) := by
  refine ⟨fun _ h => (in_rest.mp h).2, ?_⟩
  intro x hx y e
  have dx := (in_rest.mp hx).1
  have ny : ¬ O y := fun h => e.2.1 (old S y h)
  refine in_rest.mpr ⟨?_,e.2.1⟩
  rcases e.2.2.2 with a|⟨p,tp,xp,yp⟩
  · exact reg.stay x dx _ (black (reg.free x dx) ny a)
  by_cases op : O p
  · exact reg.stay x dx _ ⟨reg.free x dx,ny,e.2.2.1,.inr ⟨p,op,xp,yp⟩⟩
  exact reg.stay p (backtrace s sub reg tp op) _ (black op ny yp.symm)

end PD
