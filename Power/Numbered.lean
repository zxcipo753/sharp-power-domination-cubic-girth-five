module
public import Power.Work
public import Power.Graph
import Mathlib.Tactic.Ring
@[expose] public section
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

open scoped Classical
variable {O T : V → Prop} {D S A B K Z P : Finset V} {a b c p : V}

/-- A copy, with indices as in `nbr`. The root is vertex zero. -/
def CopyIn (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∃ f : Fin 11 ↪ V, (∀ i, f i ∈ D) ∧ ∀ i j, piece.Adj i j → G.Adj (f i) (f j)

theorem copy_splits (g : High G) (r : Cubic G) (s : Sound G O) (c : Component G O D)
    (h : CopyIn G D) : Splits G O D := by
  obtain ⟨f,fd,adj⟩ := h
  let P := univ.image f
  have fp : ∀ i, f i ∈ P := fun i => mem_image_of_mem f (mem_univ i)
  have pd : P ⊆ D := by
    intro y m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact fd i
  have fullImage : ∀ i, i ≠ 0 → ∀ y, G.Adj (f i) y → ∃ j, piece.Adj i j ∧ f j = y := by
    intro i ni y e
    obtain ⟨N,n,m⟩ := piece_branch.other i ni
    obtain ⟨M,k,l⟩ := r (f i)
    have eq : N.image f = M := by
      apply eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
        exact (l _).mpr (adj i j ((m _).mp hj))
      rw [card_image_of_injective _ f.injective,n,k]
    obtain ⟨j,mj,hj⟩ := mem_image.mp (show y ∈ N.image f by rw [eq]; exact (l _).mpr e)
    exact ⟨j,(m _).mp mj,hj⟩
  obtain ⟨S,sz,dom⟩ := piece_branch.upper
  let U := S.image f
  have cnt : U.card = 2 := (card_image_of_injective S f.injective).trans sz
  have sol : Solves G O P U := by
    refine ⟨image_mono f (subset_univ _),?_⟩
    intro y m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    refine dom (fun i => Advance G O U (f i)) ?_ ?_ i (.inl (by decide))
    · intro j nj tj k jk step
      apply Seen.force tj (adj j k jk)
      intro z e ne
      obtain ⟨l,jl,rfl⟩ := fullImage j nj z e
      exact step l jl (fun eq => ne (congrArg f eq))
    · rintro j (m|⟨k,m,e⟩)
      · exact .start (.inr (.inl (mem_image_of_mem _ m)))
      exact .start (.inr (.inr ⟨f k,mem_image_of_mem _ m,adj _ _ e⟩))
  have cost : 6*U.card ≤ P.card+1 := by
    simp [cnt,P,card_image_of_injective _ f.injective]
  refine ⟨U,split_exit g r s c cnt.le pd sol cost ⟨_,fp 0⟩ ?_⟩
  apply thin_exit g r s c.toRegion pd (fp 0)
  · exact ⟨_,fp 1,_,fp 2,f.injective.ne (by decide),
      adj 0 1 (by change (1 : Fin 11) ∈ nbr 0; decide),
      adj 0 2 (by change (2 : Fin 11) ∈ nbr 0; decide)⟩
  intro y m ne z e
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  have ni : i ≠ 0 := fun eq => ne (congrArg f eq)
  rcases e.2.2.2 with yz|⟨j,oj,ij,_⟩
  · obtain ⟨l,_,rfl⟩ := fullImage i ni z yz
    exact fp l
  obtain ⟨l,_,rfl⟩ := fullImage i ni j ij
  exact (c.free _ (fd l) oj).elim

/-- Lemma 4. The smaller-component premise is precisely the induction hypothesis. -/
theorem exit_lemma [Fintype V] (g : High G) (r : Cubic G) (s : Sound G O)
    (c : Component G O D)
    (ih : ∀ T : V → Prop, Sound G T → ∀ A, Component G T A → A.card < D.card → Bound G T A)
    (pieceIn : (∃ F ⊆ D, Fort G F ∧ F.card = 4 ∧ (missing G F O).card = 1) ∨ CopyIn G D) :
    Bound G O D := by
  have split : Splits G O D := by
    rcases pieceIn with ⟨F,sub,f,k,one⟩|copy
    · exact little g r s c sub f k one.le
    exact copy_splits g r s c copy
  obtain ⟨S,sd,_,kl,b⟩ := split
  have t := advance_sound r s S
  obtain ⟨U,hu,bu⟩ := pay_children r s c t (old S) kl (ih _ t)
    (Subset.refl _) (rest_region s c.toRegion sd)
  refine ⟨_,append_seeds sd hu,?_⟩
  have := sizes D (Advance G O S)
  have := card_union_le S U
  omega

theorem work_bound (n : ℕ) : Work.budget n ≤ 160 * (n+1)^6 := by
  unfold Work.budget Work.price Work.partBudget Work.peelBudget Work.pickBudget Work.rowBudget
  ring_nf
  omega

/-- Theorem 1. The input ordering is arbitrary. -/
theorem sharp_bound :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → Cubic G → High G →
      6 * gamma G ≤ Fintype.card V + 2 ∧
      ∀ vs : List V, vs.Nodup → (∀ x, x ∈ vs) →
        let o := Work.compute G vs
        Dominates G o.value.seeds ∧ o.value.seeds.card ≤ (Fintype.card V + 2)/6 ∧
          o.ticks ≤ 160 * (Fintype.card V + 1)^6) ∧
    (∀ ℓ : ℕ, 2 ≤ ℓ → ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      G.Connected ∧ Cubic G ∧ High G ∧ Fintype.card V = 12*ℓ - 2 ∧ gamma G = 2*ℓ) := by
  refine ⟨?_,sharpness⟩
  intro W fw dw H dec conn r g
  refine ⟨gamma_upper conn r g,?_⟩
  intro vs nodup all
  obtain ⟨_,dom,sz,cost⟩ := Work.polynomial_time H vs conn r g nodup all
  exact ⟨dom,sz,cost.trans (work_bound _)⟩

end PD
