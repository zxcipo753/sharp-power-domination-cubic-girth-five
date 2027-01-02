module
public import Power.Search
public import Power.Sharp
@[expose] public section
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

open scoped Classical
variable {O T : V → Prop} {D S A B K Z P : Finset V} {a b c p : V}

theorem whole_component (conn : G.Connected) [Fintype V] :
    Component G (pred ∅) univ := by
  have free : ∀ x : V, ¬ pred ∅ x := by simp [pred]
  let ne := conn.nonempty
  refine ⟨⟨fun x _ => free x,fun _ _ y _ => mem_univ y⟩,univ_nonempty,?_⟩
  intro B _ live reg y _
  obtain ⟨a,ha⟩ := live
  have reach := conn.preconnected a y
  rw [SimpleGraph.reachable_iff_reflTransGen] at reach
  induction reach with
  | refl => exact ha
  | tail _ e ih => exact reg.stay _ (ih (mem_univ _)) _ (black (free _) (free _) e)

theorem empty_sound (G : SimpleGraph V) : Sound G (pred ∅) := by
  exact ⟨fun x m => (notMem_empty x m).elim,fun x m => (notMem_empty x m).elim⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem relative (conn : G.Connected) (r : Cubic G) (g : High G)
    (s : Sound G O) (c : Component G O D) : Bound G O D := by
  let I := univ.filter O
  have eq : pred I = O := by funext x; simp [pred,I]
  have all : ∀ x : V, x ∈ (univ : Finset V).toList := by simp
  rw [← eq] at s c ⊢
  obtain ⟨sol,_,b⟩ := relative_run conn g r (Scan.valid G _ all) s c
  exact ⟨_,sol,b⟩

def algorithm (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) : Output V :=
  solve (Scan.engine G vs) (Fintype.card V) ∅ univ

theorem upper (conn : G.Connected) (r : Cubic G) (g : High G)
    (vs : List V) (all : ∀ x, x ∈ vs) :
    let o := algorithm G vs
    Dominates G o.seeds ∧ o.seeds.card ≤ (Fintype.card V + 2)/6 ∧
      o.calls ≤ 4*Fintype.card V+1 := by
  have spec := relative_run conn g r (Scan.valid G vs all) (empty_sound G) (whole_component conn)
  rw [card_univ] at spec
  obtain ⟨sol,calls,b⟩ := spec
  have eq : ∀ S : Finset V, Advance G (pred ∅) S = Seen G (Sees G S) := by
    intro S
    unfold Advance
    simp [pred]
  refine ⟨?_,Nat.le_div_iff_mul_le (by decide : 0 < 6) |>.mpr ?_,calls⟩
  · intro i
    have h := sol.2 i (mem_univ i)
    rwa [eq] at h
  rw [Nat.mul_comm]
  exact b

theorem gamma_upper (conn : G.Connected) (r : Cubic G) (g : High G) :
    6 * gamma G ≤ Fintype.card V + 2 := by
  obtain ⟨h,b,_⟩ := upper conn r g (univ.toList) (by simp)
  have := gamma_le h
  omega

end PD
