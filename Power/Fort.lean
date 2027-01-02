module
public import Power.Basic
@[expose] public section

/-!
For a fixed label a each neighbor supplies a leg to another label. High girth
makes the three chosen endpoints distinct. The resulting bijection also rules
out an extra label at a port. A direct wire uses its first endpoint as its index.
-/
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

def Fort (G : SimpleGraph V) (F : Finset V) : Prop :=
  F.Nonempty ∧ ∀ p, p ∉ F → ∀ x ∈ F, G.Adj p x → ∃ y ∈ F, y ≠ x ∧ G.Adj p y

def Interior (G : SimpleGraph V) (O : V → Prop) (x : V) : Prop :=
  O x ∧ ∀ y, G.Adj x y → O y

def Sound (G : SimpleGraph V) (O : V → Prop) : Prop :=
  Closed G O ∧ ∀ x, O x → ∃ y, O y ∧ G.Adj x y

def Leg (G : SimpleGraph V) (F : Finset V) (a b p : V) : Prop :=
  G.Adj a p ∧ (p = b ∨ p ∉ F ∧ G.Adj p b)

variable {F : Finset V} {a b c d p q : V} {O : V → Prop}

theorem unique_leg (g : High G) (ne : a ≠ b)
    (u : Leg G F a b p) (v : Leg G F a b q) : p = q := by
  rcases u with ⟨ap, rfl | ⟨_, pb⟩⟩ <;> rcases v with ⟨aq, h | ⟨_, qb⟩⟩
  · exact h.symm
  · exact (g.1 _ _ _ ap qb.symm aq.symm).elim
  · subst q; exact (g.1 _ _ _ ap pb aq.symm).elim
  exact (g.2 _ _ _ _ ap pb qb.symm aq.symm).resolve_left ne

theorem leg_bijective [DecidableEq V] (g : High G) (r : Cubic G) (f : Fort G F)
    (k : F.card = 4) (ha : a ∈ F) :
    (∀ b ∈ F, a ≠ b → ∃ p, Leg G F a b p) ∧
    ∀ b ∈ F, a ≠ b → ∀ c ∈ F, a ≠ c → ∀ p, Leg G F a b p → Leg G F a c p → b = c := by
  classical
  obtain ⟨N, n, e⟩ := r a
  have ex : ∀ p ∈ N, ∃ b ∈ F.erase a, Leg G F a b p := by
    intro p hp
    have ap := (e p).mp hp
    by_cases h : p ∈ F
    · exact ⟨p, mem_erase.mpr ⟨ap.ne.symm,h⟩,ap,.inl rfl⟩
    obtain ⟨b, hb, ne, eb⟩ := f.2 p h a ha ap.symm
    exact ⟨b,mem_erase.mpr ⟨ne,hb⟩,ap,.inr ⟨h,eb⟩⟩
  choose! t mem leg using ex
  have inj : Set.InjOn t N := by
    intro p hp q hq eq
    exact unique_leg g (mem_erase.mp (mem p hp)).1.symm (leg p hp)
      (eq.symm ▸ leg q hq : Leg G F a (t p) q)
  have im : N.image t = F.erase a := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr mem)
    rw [card_image_of_injOn inj, n, card_erase_of_mem ha, k]
  have sur : ∀ b ∈ F, a ≠ b → ∃ p, t p = b ∧ Leg G F a b p := by
    intro b hb ne
    have h : b ∈ N.image t := im.symm ▸ mem_erase.mpr ⟨ne.symm, hb⟩
    obtain ⟨p,hp,eq⟩ := mem_image.mp h
    subst b; exact ⟨p,rfl,leg p hp⟩
  constructor
  · intro b hb ne
    obtain ⟨p,_,l⟩ := sur b hb ne
    exact ⟨p,l⟩
  intro b hb ab c hc ac p u v
  obtain ⟨i,ti,li⟩ := sur b hb ab
  obtain ⟨j,tj,lj⟩ := sur c hc ac
  rw [unique_leg g ab li u] at ti
  rw [unique_leg g ac lj v] at tj
  exact ti.symm.trans tj

theorem full (r : Cubic G) (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∀ x, G.Adj a x → x = b ∨ x = c ∨ x = d := by
  classical
  obtain ⟨N, n, e⟩ := r a
  have eq : ({b,c,d} : Finset V) = N := by
    apply eq_of_subset_of_card_le
    · intro x hx; simp at hx; rw [e]; rcases hx with rfl | rfl | rfl <;> assumption
    · simp [n,bc,bd,cd]
  intro x hx
  have h := (e x).mpr hx
  rwa [← eq, mem_insert, mem_insert, mem_singleton] at h

theorem inside (r : Cubic G) (cl : Closed G O) (oa : O a)
    (ab : G.Adj a b) (ac : G.Adj a c) (bc : b ≠ c) (ob : O b) (oc : O c) :
    Interior G O a := by
  refine ⟨oa, ?_⟩
  intro d ad
  by_cases bd : b = d
  · exact bd ▸ ob
  by_cases cd : c = d
  · exact cd ▸ oc
  apply cl a oa d ad
  intro x hx ne
  rcases full r ab ac ad bc bd cd x hx with rfl | rfl | eq
  · exact ob
  · exact oc
  contradiction

def Wire (G : SimpleGraph V) (F : Finset V) (a b p : V) : Prop :=
  (G.Adj a b ∧ p = a) ∨ (p ∉ F ∧ G.Adj a p ∧ G.Adj b p)

open scoped Classical in
noncomputable def Flag (G : SimpleGraph V) (O : V → Prop) (a b p : V) : Prop :=
  if _ : G.Adj a b then O a ∧ O b else O p

theorem Wire.kind (u : Wire G F a b p) (g : High G) :
    (G.Adj a b ∧ p = a) ∨ (¬ G.Adj a b ∧ p ∉ F ∧ G.Adj a p ∧ G.Adj b p) :=
  u.imp_right fun h => ⟨fun e => g.1 _ _ _ e h.2.2 h.2.1.symm, h⟩

theorem make_wire [DecidableEq V] (g : High G) (r : Cubic G) (f : Fort G F)
    (k : F.card = 4) (ha : a ∈ F) (hb : b ∈ F) (ne : a ≠ b) :
    ∃ p, Wire G F a b p := by
  obtain ⟨p,e,eq | ⟨np,pb⟩⟩ := (leg_bijective g r f k ha).1 b hb ne
  · subst p; exact ⟨a,.inl ⟨e,rfl⟩⟩
  exact ⟨p,.inr ⟨np,e,pb.symm⟩⟩

theorem matching [DecidableEq V] (g : High G) (r : Cubic G) (f : Fort G F)
    (k : F.card = 4) (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (bc : b ≠ c)
    (ab : G.Adj a b) (ac : G.Adj a c) : False := by
  obtain ⟨p,e,h | ⟨np,pc⟩⟩ := (leg_bijective g r f k hb).1 c hc bc
  · subst p; exact g.1 _ _ _ ab e ac.symm
  · exact np (((g.2 _ _ _ _ e pc ac.symm ab).resolve_left bc).symm ▸ ha)

theorem port_unique [DecidableEq V] (g : High G) (r : Cubic G) (f : Fort G F)
    (k : F.card = 4) (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (ab : a ≠ b)
    (np : p ∉ F) (ap : G.Adj a p) (bp : G.Adj b p) (cp : G.Adj c p) : c = a ∨ c = b := by
  by_cases ac : a = c
  · exact .inl ac.symm
  exact .inr ((leg_bijective g r f k ha).2 c hc ac b hb ab p
    ⟨ap,.inr ⟨np,cp.symm⟩⟩ ⟨ap,.inr ⟨np,bp.symm⟩⟩)

theorem wire_distinct [DecidableEq V] (g : High G) (r : Cubic G) (f : Fort G F)
    (k : F.card = 4) (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F)
    (ab : a ≠ b) (diff : (c ≠ a ∧ c ≠ b) ∨ (d ≠ a ∧ d ≠ b))
    (u : Wire G F a b p) (v : Wire G F c d q) : p ≠ q := by
  rintro rfl
  rcases u with ⟨e,rfl⟩ | ⟨np,ap,bp⟩
  · rcases v with ⟨e',rfl⟩ | h
    · exact matching g r f k ha hb hd (by grind) e e'
    · exact h.1 ha
  · rcases v with ⟨_,rfl⟩ | ⟨_,cp,dp⟩
    · exact np hc
    have := port_unique g r f k ha hb hc ab np ap bp cp
    have := port_unique g r f k ha hb hd ab np ap bp dp
    grind

theorem port_blue {T : V → Prop} (r : Cubic G) (s : Sound G O) (cl : Closed G T)
    (le : ∀ x, O x → T x) (na : ¬ O a) (nb : ¬ O b) (ap : G.Adj a p)
    (bp : G.Adj b p) (op : O p) : T a ↔ T b := by
  obtain ⟨z,oz,pz⟩ := s.2 p op
  exact ⟨fun ta => (inside r cl (le p op) pz ap.symm (by grind) (le z oz) ta).2 b bp.symm,
    fun tb => (inside r cl (le p op) pz bp.symm (by grind) (le z oz) tb).2 a ap.symm⟩

end PD
