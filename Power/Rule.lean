module
public import Power.Choice
@[expose] public section

/-!
Good is the polynomial search predicate. The initial test for a split pays for
any exceptional configuration that could appear later in a run.
-/
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

open scoped Classical
variable {O T : V → Prop} {D S A B K Z P : Finset V} {a b c p : V}

variable [Fintype V] {I : V → Prop} {L : Finset V}

def Good (G : SimpleGraph V) (O : V → Prop) (D : Finset V) (a : V) : Prop :=
  a ∈ D ∧ ((∃ F ⊆ D, Fort G F ∧ F.card = 4 ∧
    ∀ p, Sees G F p → Interior G (Advance G O {a}) p) ∨
    (Hard G O D ∧ ((∀ x, ¬ O x) ∨ Normal G O D a)))

theorem rule_exists (conn : G.Connected) (g : High G) (r : Cubic G)
    (si : Sound G I) (c : Component G I L) (skip : ¬ Splits G I L)
    (s : Sound G O) (reg : Region G O D) (dl : D ⊆ L) (live : D.Nonempty) :
    ∃ a, Good G O D a := by
  by_cases hard : Hard G O D
  · by_cases empty : ∀ x, ¬ O x
    · obtain ⟨a,ha⟩ := live
      exact ⟨a,ha,.inr ⟨hard,.inl empty⟩⟩
    push Not at empty
    suffices ∃ a ∈ D, Normal G O D a by
      obtain ⟨a,ha,n⟩ := this
      exact ⟨a,ha,.inr ⟨hard,.inr n⟩⟩
    by_cases all : ∀ a ∈ D, Touched G O a
    · exact all_touched g r s reg hard live all
    push Not at all
    obtain ⟨v,hv,nv⟩ := all
    obtain ⟨b,hb,nb,x,bx,tx⟩ := find_border conn reg empty hv nv
    obtain ⟨h,y,z,w,t,l,ny,nz⟩ := build_frame g r s reg hb nb bx tx
    exact (frame_step g r s reg hard si c dl hb l ny nz).resolve_left skip
  unfold Hard at hard
  push Not at hard
  obtain ⟨F,sub,f,k,low⟩ := hard
  obtain ⟨a,ha,na,done⟩ := finish g r s f k (fun _ m => reg.free _ (sub m)) (.inl (by omega))
  rw [move_eq] at done
  exact ⟨a,hood_sub reg sub (in_rest.mpr ⟨in_hood.mpr ha,na⟩),.inl ⟨F,sub,f,k,done⟩⟩

noncomputable def slack (O : V → Prop) : ℕ := if ∀ x, ¬ O x then 2 else 0

theorem good_pays (g : High G) (r : Cubic G) (s : Sound G O) (reg : Region G O D)
    (h : Good G O D a) : Pays G O D a (slack O) := by
  rcases h with ⟨ha,⟨F,sub,f,k,done⟩|⟨hard,alt⟩⟩
  · exact finish_pays g r s reg f k sub ha done _
  unfold slack
  split
  · exact first_pays g r s reg hard ha
  rename_i n
  obtain ⟨six,two,safe⟩ := alt.resolve_left n
  exact ordinary_pays g r s reg hard ha six two safe

omit [Fintype V] in
theorem gain_live (ha : a ∈ D) : (gain D (Advance G O {a})).Nonempty :=
  ⟨a,in_gain.mpr ⟨ha,(from_seed G O a).1⟩⟩

theorem no_debt (g : High G) (r : Cubic G) (si : Sound G I)
    (c : Component G I L) (skip : ¬ Splits G I L)
    {n : ℕ} (pack : Pack G I L A n) : n = 0 := by
  apply empty_cost pack
  intro F sub f k
  by_contra! bad
  exact skip (little g r si c sub f k (by omega))

end PD
