module
public import Power.Pieces
@[expose] public section

/-!
Interior vertices cannot occur in a surviving fort neighborhood. Three new
interior vertices rule out gain four unless the entire gain is already a fort.
-/
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

open scoped Classical
variable {O T : V → Prop} {D S A B K Z P : Finset V} {a b c p : V}

variable {v x h y z w t : V}

theorem contains (r : Cubic G) (s : Sound G O) (reg : Region G O D)
    (cl : Closed G T) (le : ∀ x, O x → T x) (aD : a ∈ D) (i : Interior G T a) :
    ∀ b, R G O a b → b ∈ gain D T := by
  intro b e
  refine in_gain.mpr ⟨reg.stay _ aD _ e,?_⟩
  by_contra nb
  exact nb (i.2 _ (cross r s cl le i.1 nb e))

theorem at_least_four (g : High G) (r : Cubic G) (s : Sound G O) (reg : Region G O D)
    (ha : a ∈ D) : 4 ≤ (gain D (Advance G O {a})).card := by
  have it := from_seed G O a
  have sub : insert a (D.filter (R G O a)) ⊆ gain D (Advance G O {a}) := by
    apply insert_subset (in_gain.mpr ⟨ha,it.1⟩)
    exact fun _ m => contains r s reg (seen_closed _ _) (old _) ha it _ (mem_filter.mp m).2
  have := card_le_card sub
  rw [card_insert_of_notMem (by simp [R]),residual_degree g r s reg ha] at this
  exact this

theorem region_fort (cl : Closed G O) (reg : Region G O D) (live : D.Nonempty) :
    Fort G D ∧ ∀ p, Sees G D p → p ∉ D → O p := by
  have ext : ∀ p, Sees G D p → p ∉ D → O p := by
    intro p hp np
    obtain ⟨a,ha,e⟩ := hp.resolve_left np
    by_contra n
    exact np (reg.stay _ ha _ (black (reg.free _ ha) n e))
  refine ⟨⟨live,?_⟩,ext⟩
  intro p np a ha pa
  have op := ext p (.inr ⟨a,ha,pa.symm⟩) np
  obtain ⟨b,bp,ne,nb⟩ := other cl op pa.symm (reg.free _ ha)
  exact ⟨b,reg.stay _ ha _ ⟨reg.free _ ha,nb,ne.symm,.inr ⟨p,op,pa.symm,bp⟩⟩,ne,bp.symm⟩

noncomputable def insideSet (G : SimpleGraph V) (D : Finset V) (T : V → Prop) :=
  D.filter (Interior G T)

@[simp] theorem in_inside : a ∈ insideSet G D T ↔ a ∈ D ∧ Interior G T a := mem_filter

theorem inside_sub (G : SimpleGraph V) (D : Finset V) (T : V → Prop) :
    insideSet G D T ⊆ gain D T :=
  fun _ m => in_gain.mpr ⟨(in_inside.mp m).1,(in_inside.mp m).2.1⟩

theorem avoid_size (sub : K ⊆ gain D T) (avoid : ∀ a ∈ insideSet G D T, a ∉ K) :
    K.card + (insideSet G D T).card ≤ (gain D T).card := by
  rw [← card_union_of_disjoint (disjoint_right.mpr avoid)]
  exact card_le_card (union_subset sub (inside_sub _ _ _))

variable [Fintype V]

theorem three_gain (g : High G) (r : Cubic G) (s : Sound G O) (reg : Region G O D)
    (hard : Hard G O D) (ha : a ∈ D)
    (three : 3 ≤ (insideSet G D (Advance G O {a})).card) :
    6 ≤ (gain D (Advance G O {a})).card := by
  let T := Advance G O {a}
  let K := gain D T
  let I := insideSet G D T
  have four := at_least_four g r s reg ha
  have even := even_gain g r s reg (singleton_subset_iff.mpr ha)
  by_contra! small
  have sz : K.card = 4 := by unfold K T; omega
  have kd : K ⊆ D := fun _ m => (in_gain.mp m).1
  have inner : ∀ x ∈ I, ∀ y ∈ K, x ≠ y → R G O x y := by
    intro x hx
    obtain ⟨dx,i⟩ := in_inside.mp hx
    have eq : insert x (D.filter (R G O x)) = K := by
      apply eq_of_subset_of_card_le
      · apply insert_subset (in_gain.mpr ⟨dx,i.1⟩)
        exact fun _ m => contains r s reg (seen_closed _ _) (old _) dx i _ (mem_filter.mp m).2
      rw [card_insert_of_notMem (by simp [R]),residual_degree g r s reg dx,sz]
    intro y hy ne
    rw [← eq] at hy
    exact (mem_filter.mp ((mem_insert.mp hy).resolve_left (Ne.symm ne))).2
  have rg : Region G O K := by
    refine ⟨fun _ m => reg.free _ (kd m),?_⟩
    intro x hx y e
    by_cases ix : x ∈ I
    · obtain ⟨dx,i⟩ := in_inside.mp ix
      exact contains r s reg (seen_closed _ _) (old _) dx i _ e
    have eq : I = D.filter (R G O x) := by
      apply eq_of_subset_of_card_le
      · intro j hj
        exact mem_filter.mpr ⟨(in_inside.mp hj).1,(inner j hj x hx (by grind)).rev⟩
      rw [residual_degree g r s reg (kd hx)]
      exact three
    apply inside_sub G D T
    change y ∈ I
    rw [eq]
    exact mem_filter.mpr ⟨reg.stay _ (kd hx) _ e,e⟩
  obtain ⟨f,ext⟩ := region_fort s.1 rg (card_pos.mp (by omega))
  have empty : missing G K O = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨_,np,m,no⟩ := mem_filter.mp hp
    exact no (ext p (.inr m) np)
  have h := hard K kd f sz
  simp [empty] at h

theorem safe_of_three (reg : Region G O D) (hard : Hard G O D)
    (le : ∀ x, O x → T x) (three : 3 ≤ (insideSet G D T).card)
    (six : (gain D T).card = 6) : Safe G T D := by
  intro F sub f k zero
  have h := hard F (fun _ m => (in_rest.mp (sub m)).1) f k
  rw [port_count reg le sub, zero] at h
  have := avoid_size (inter_subset_left (s₁ := gain D T) (s₂ := hood G F))
    (G := G) (fun _ hi m => no_overlap sub (in_inside.mp hi).2 (mem_inter.mp m).2)
  omega

theorem ordinary_pays (g : High G) (r : Cubic G) (s : Sound G O) (reg : Region G O D)
    (hard : Hard G O D) (ha : a ∈ D)
    (six : 6 ≤ (gain D (Advance G O {a})).card)
    (two : 2 ≤ (insideSet G D (Advance G O {a})).card)
    (safe : (gain D (Advance G O {a})).card = 6 → Safe G (Advance G O {a}) D) :
    Pays G O D a 0 := by
  intro A n pack
  refine ⟨_,_,.nil,?_⟩
  have := even_gain g r s reg (singleton_subset_iff.mpr ha)
  have := avoid_size (inter_subset_left (s₁ := gain D (Advance G O {a})) (s₂ := A))
    (G := G) (fun _ hi m => pack.avoid (in_inside.mp hi).2 (mem_inter.mp m).2)
  obtain ⟨b,c⟩ := ordinary_charge reg (old _) hard pack
  by_cases eq : (gain D (Advance G O {a})).card = 6
  · have := c (safe eq); omega
  omega

theorem first_pays (g : High G) (r : Cubic G) (s : Sound G O) (reg : Region G O D)
    (hard : Hard G O D) (ha : a ∈ D) : Pays G O D a 2 := by
  intro A n pack
  refine ⟨_,_,.nil,?_⟩
  have := at_least_four g r s reg ha
  have := even_gain g r s reg (singleton_subset_iff.mpr ha)
  have := avoid_size (inter_subset_left (s₁ := gain D (Advance G O {a})) (s₂ := A))
    (G := G) (fun _ hi m => pack.avoid (in_inside.mp hi).2 (mem_inter.mp m).2)
  have := (ordinary_charge reg (old _) hard pack).1
  have := card_pos.mpr (show (insideSet G D (Advance G O {a})).Nonempty from
    ⟨a,in_inside.mpr ⟨ha,from_seed _ _ _⟩⟩)
  omega

def Normal (G : SimpleGraph V) (O : V → Prop) (D : Finset V) (a : V) : Prop :=
  let T := Advance G O {a}
  6 ≤ (gain D T).card ∧ 2 ≤ (insideSet G D T).card ∧
    ((gain D T).card = 6 → Safe G T D)

theorem three_normal (g : High G) (r : Cubic G) (s : Sound G O) (reg : Region G O D)
    (hard : Hard G O D) (ha : a ∈ D) (three : 3 ≤ (insideSet G D (Advance G O {a})).card) :
    Normal G O D a :=
  ⟨three_gain g r s reg hard ha three,(by omega),safe_of_three reg hard (old _) three⟩

end PD
