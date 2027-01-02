module
public import Power.Residual
@[expose] public section

/-!
edges counts oriented incidences. This makes the count additive in either set.
Parity follows by deleting one vertex and counting its incidences in both directions.
-/
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

open scoped Classical
variable {O T : V → Prop} {D S A B K Z P : Finset V} {a b c p : V}

noncomputable def edges (G : SimpleGraph V) (O : V → Prop) (A B : Finset V) :=
  ∑ x ∈ A, (B.filter (R G O x)).card

theorem rev (G : SimpleGraph V) (O : V → Prop) (A B : Finset V) :
    edges G O A B = edges G O B A := by
  simp only [edges,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
    simp only [show R G O x y ↔ R G O y x from ⟨R.rev,R.rev⟩]

theorem eadd (G : SimpleGraph V) (O : V → Prop) (A : Finset V) (h : Disjoint B K) :
    edges G O A (B ∪ K) = edges G O A B + edges G O A K := by
  rw [rev,rev G O A B,rev G O A K]; exact sum_union h

theorem esplit (G : SimpleGraph V) (O : V → Prop) (A : Finset V) (sub : B ⊆ K) :
    edges G O A K = edges G O A B + edges G O A (K \ B) := by
  rw [← eadd G O A disjoint_sdiff_self_right,union_sdiff_of_subset sub]

theorem esplit' (G : SimpleGraph V) (O : V → Prop) (A : Finset V) (sub : B ⊆ K) :
    edges G O K A = edges G O B A + edges G O (K \ B) A := by
  rw [rev,esplit G O A sub,rev G O A B, rev G O A]

theorem edge_one (ha : a ∈ A) (hb : b ∈ B) (e : R G O a b) :
    1 ≤ edges G O A B := by
  have i : 1 ≤ (B.filter (R G O a)).card := card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,e⟩⟩
  exact i.trans (single_le_sum (f := fun x => (B.filter (R G O x)).card)
    (fun _ _ => Nat.zero_le _) ha)

theorem edge_two (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ B) (bc : b ≠ c)
    (e : R G O a b) (j : R G O a c) : 2 ≤ edges G O A B := by
  have h : ({b,c} : Finset V) ⊆ B.filter (R G O a) := by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl <;> simp_all only [mem_filter, and_self]
  have i := card_le_card h
  rw [show ({b,c} : Finset V).card = 2 by simp [bc]] at i
  exact i.trans (single_le_sum (f := fun x => (B.filter (R G O x)).card)
    (fun _ _ => Nat.zero_le _) ha)

theorem edge_degree (g : High G) (r : Cubic G) (s : Sound G O) (reg : Region G O D)
    (sub : A ⊆ D) : edges G O A D = A.card * 3 :=
  sum_const_nat fun _ h => residual_degree g r s reg (sub h)

theorem edge_even (G : SimpleGraph V) (O : V → Prop) (A : Finset V) :
    ∃ n, edges G O A A = 2*n := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp [edges]⟩
  | @insert x A ne ih =>
    obtain ⟨n,hn⟩ := ih
    have d : Disjoint {x} A := by simpa
    have no : edges G O {x} {x} = 0 := by simp [edges, R]
    refine ⟨n + edges G O {x} A, ?_⟩
    rw [← singleton_union,eadd _ _ _ d,rev,rev G O _ A,eadd _ _ _ d,eadd _ _ _ d,
      rev G O A {x}]
    omega

theorem even_region (g : High G) (r : Cubic G) (s : Sound G O) (reg : Region G O D) :
    D.card % 2 = 0 := by
  obtain ⟨n,hn⟩ := edge_even G O D
  rw [edge_degree g r s reg (Subset.refl D)] at hn
  omega

theorem cut (h : Component G O D) (sub : A ⊆ D) (live : A.Nonempty)
    (out : ¬ D ⊆ A) : ∃ x ∈ A, ∃ y ∈ D, y ∉ A ∧ R G O x y := by
  by_contra miss
  apply out
  apply h.minimal A sub live
  refine ⟨fun x hx => h.free x (sub hx), ?_⟩
  intro x hx y e
  by_contra ny
  exact miss ⟨x,hx,y,h.stay x (sub hx) y e,ny,e⟩

theorem get_component (reg : Region G O D) (live : D.Nonempty) :
    ∃ A ⊆ D, Component G O A := by
  let pool := D.powerset.filter fun A => A.Nonempty ∧ Region G O A
  have mem : D ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl D),live,reg⟩
  obtain ⟨A,hA,m⟩ := exists_min_image pool card ⟨D,mem⟩
  obtain ⟨ad,l,u⟩ := mem_filter.mp hA
  have sub := mem_powerset.mp ad
  refine ⟨A,sub,u,l,?_⟩
  intro B ba bl br
  have e := m B (mem_filter.mpr ⟨mem_powerset.mpr (ba.trans sub),bl,br⟩)
  exact (eq_of_subset_of_card_le ba e).ge

theorem remainder (reg : Region G O D) (h : Region G O A) : Region G O (D \ A) := by
  refine ⟨fun _ m => reg.free _ (mem_sdiff.mp m).1,?_⟩
  intro x hx y e
  obtain ⟨dx,nx⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨reg.stay _ dx _ e,fun ay => nx (h.stay _ ay _ e.rev)⟩

theorem sizes (D : Finset V) (T : V → Prop) : (gain D T).card + (rest D T).card = D.card :=
  card_filter_add_card_filter_not _

theorem rest_eq (D : Finset V) (T : V → Prop) : rest D T = D \ gain D T := by
  ext; simp; tauto

end PD
