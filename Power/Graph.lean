module
public import Power.Main
@[expose] public section
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

open scoped Classical
variable {O T : V → Prop} {D S A B K Z P : Finset V} {a b c p : V}

/-- Observed vertices are isolated. Restricting to their complement gives H(O). -/
def residual (G : SimpleGraph V) (O : V → Prop) : SimpleGraph V where
  Adj := R G O
  symm := ⟨fun _ _ => R.rev⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

theorem component_iff [Fintype V] : Component G O D ↔
    ∃ a, ¬ O a ∧ ∀ b, b ∈ D ↔ (residual G O).Reachable a b := by
  have path : ∀ A, Region G O A → ∀ a ∈ A, ∀ b, (residual G O).Reachable a b → b ∈ A := by
    intro A r i hi j reach
    rw [SimpleGraph.reachable_iff_reflTransGen] at reach
    induction reach with
    | refl => exact hi
    | tail _ e ih => exact r.stay _ ih _ e
  constructor
  · intro c
    obtain ⟨i,hi⟩ := c.live
    let A := D.filter ((residual G O).Reachable i)
    have sub : A ⊆ D := filter_subset _ _
    have rg : Region G O A := by
      refine ⟨fun _ m => c.free _ (sub m),?_⟩
      intro x hx y e
      have xy : (residual G O).Adj x y := e
      exact mem_filter.mpr ⟨c.stay x (sub hx) y e,(mem_filter.mp hx).2.trans xy.reachable⟩
    have da := c.minimal A sub ⟨i,mem_filter.mpr ⟨hi,.rfl⟩⟩ rg
    exact ⟨i,c.free _ hi,fun b => ⟨fun m => (mem_filter.mp (da m)).2,
      path _ c.toRegion i hi b⟩⟩
  rintro ⟨i,ni,eq⟩
  refine ⟨⟨?_,?_⟩,⟨i,(eq i).mpr .rfl⟩,?_⟩
  · intro x m
    have rx := (eq x).mp m
    clear m
    rw [SimpleGraph.reachable_iff_reflTransGen] at rx
    induction rx with
    | refl => exact ni
    | tail _ e _ => exact (show R G O _ _ from e).2.1
  · intro x m y e
    have xy : (residual G O).Adj x y := e
    exact (eq _).mpr (((eq _).mp m).trans xy.reachable)
  · intro A ad live reg x dx
    obtain ⟨a,ha⟩ := live
    exact path A reg a ha x (((eq _).mp (ad ha)).symm.trans ((eq _).mp dx))

theorem force_round_exact [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (A : Finset V) (y : V) :
    y ∈ Scan.forceRound G A \ A ↔
      ∃ x ∈ A, G.Adj x y ∧ y ∉ A ∧ ∀ z, G.Adj x z → z ∉ A → z = y := by
  simp only [mem_sdiff,Scan.forceRound,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨m,ny⟩
    obtain ⟨x,hx,e,t⟩ := m.resolve_left ny
    exact ⟨x,hx,e,ny,fun z ez nz => by by_contra ne; exact nz (t z ez ne)⟩
  rintro ⟨x,hx,e,ny,t⟩
  exact ⟨.inr ⟨x,hx,e,fun z ez ne => by by_contra nz; exact ne (t z ez nz)⟩,ny⟩

theorem component_bound [Fintype V] [DecidableEq V] (conn : G.Connected)
    (r : Cubic G) (g : High G) (s : Sound G O) (c : Component G O D) : Bound G O D := by
  classical
  exact relative conn r g s c

theorem universal_bound [Fintype V] [DecidableEq V] (conn : G.Connected)
    (r : Cubic G) (g : High G) : 6 * gamma G ≤ Fintype.card V + 2 := by
  classical
  exact gamma_upper conn r g

end PD
