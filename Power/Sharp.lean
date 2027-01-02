module
public import Power.Join
@[expose] public section

/-!
Each row includes the root. To exclude a single seed it suffices to give a proper
closed superset of the initial observations. The upper bound is independent of
the universal estimate. Grow a branch by joining a new singleton to the old
root and to a fresh copy, then finish with one last bridge.
-/
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

/-- Vertex order h,w,x,a,c,b,d,t,v,y,z. -/
def nbr : Fin 11 → List (Fin 11)
  | 0 => [1,2]
  | 1 => [0,3,4]
  | 2 => [0,7,8]
  | 3 => [5,1,9]
  | 4 => [6,1,10]
  | 5 => [3,7,10]
  | 6 => [4,7,9]
  | 7 => [5,6,2]
  | 8 => [2,9,10]
  | 9 => [3,6,8]
  | _ => [5,4,8]

/-- Every listed edge of J occurs in both directions. -/
theorem piece_symm : Std.Symm (fun x y : Fin 11 => y ∈ nbr x) := by
  constructor
  intro x
  fin_cases x <;> decide

/-- No vertex of J lists itself as a neighbor. -/
theorem piece_loopless : Std.Irrefl (fun x y : Fin 11 => y ∈ nbr x) := by
  constructor
  intro x
  fin_cases x <;> decide

def piece : SimpleGraph (Fin 11) where
  Adj x y := y ∈ nbr x
  symm := piece_symm
  loopless := piece_loopless

set_option maxHeartbeats 3000000 in
theorem piece_high : High piece := by
  have t : ∀ a : Fin 11, ∀ b ∈ nbr a, ∀ c ∈ nbr b, a ∉ nbr c := by
    intro a
    fin_cases a <;> decide
  have q : ∀ a : Fin 11, ∀ b ∈ nbr a, ∀ c ∈ nbr b, ∀ d ∈ nbr c,
      a ∈ nbr d → a = c ∨ b = d := by
    intro a
    fin_cases a <;> decide
  exact ⟨fun a b c ab bc => t a b ab c bc, fun a b c d ab bc cd => q a b ab c bc d cd⟩

theorem piece_conn : piece.Connected := by
  have h : ∀ x : Fin 11, x ≠ 0 → ∃ y : Fin 11, y < x ∧ y ∈ nbr x := by decide
  have r : ∀ x, piece.Reachable 0 x := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_cases e : x = 0
      · subst x; exact .rfl
      obtain ⟨y, hy, a⟩ := h x e
      exact (ih y hy).trans (Adj.symm (G := piece) (v := y) (u := x) a).reachable
  exact ⟨fun x y => (r x).symm.trans (r y)⟩

def row : Fin 11 → List (Fin 11)
  | 0 => [0,1,2]
  | 1 => [0,3,4,1,2]
  | 2 => [0,7,8,1,2]
  | 3 => [0,3,5,4,1,2,9]
  | 4 => [0,3,4,6,1,2,10]
  | 5 => [0,3,5,7,10]
  | 6 => [0,4,6,7,9]
  | 7 => [0,5,6,7,8,1,2]
  | 8 => [0,7,8,1,2,9,10]
  | 9 => [0,3,6,8,9]
  | _ => [0,5,4,8,10]

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 4096 in
theorem piece_lower (S : Finset (Fin 11))
    (h : Covers piece (fun x => x = 0 ∨ Sees piece S x)) : 2 ≤ S.card := by
  by_contra! small
  obtain ⟨s, hs⟩ : ∃ s, ∀ x ∈ S, x = s := by
    rcases S.eq_empty_or_nonempty with e | ⟨s, hs⟩
    · exact ⟨0, by simp [e]⟩
    exact ⟨s, fun x hx => card_le_one.mp (by omega : S.card ≤ 1) x hx s hs⟩
  have cert : ∀ i : Fin 11, (0 : Fin 11) ∈ row i ∧ i ∈ row i ∧
      (∀ j ∈ nbr i, j ∈ row i) ∧ (∃ j : Fin 11, j ∉ row i) ∧
      ∀ x ∈ row i, ∀ y ∈ nbr x, y ∈ row i ∨ ∃ z ∈ nbr x, z ≠ y ∧ z ∉ row i := by
    intro i
    fin_cases i <;> decide
  obtain ⟨o, u, v, ⟨j, hj⟩, f⟩ := cert s
  apply hj
  apply covers_iff.mp h (fun x => x ∈ row s) _ _ j
  · intro x hx y e t
    rcases f x hx y e with hy | ⟨z, ez, ne, nz⟩
    · exact hy
    exact (nz (t z ez ne)).elim
  · rintro x (rfl | hx | ⟨y, hy, e⟩)
    · exact o
    · exact (hs x hx).symm ▸ u
    · exact v x (hs y hy ▸ e : piece.Adj s x)

theorem piece_branch : Branch piece 0 2 2 := by
  refine ⟨piece_high, piece_conn, ⟨(nbr 0).toFinset, by decide,
    fun y => List.mem_toFinset⟩, ?_, piece_lower, ?_⟩
  · have c : ∀ x : Fin 11, x ≠ 0 → (nbr x).Nodup ∧ (nbr x).length = 3 := by decide
    intro x hx
    exact ⟨(nbr x).toFinset, (List.toFinset_card_of_nodup (c x hx).1).trans (c x hx).2,
      fun y => List.mem_toFinset⟩
  · refine ⟨{0,6}, by decide, ?_⟩
    intro O f i
    have u : O 0 := i 0 (.inl (by decide))
    have d : O 6 := i 6 (.inl (by decide))
    have w : O 1 := i 1 (.inr ⟨0, by decide, by change (1 : Fin 11) ∈ nbr 0; decide⟩)
    have x : O 2 := i 2 (.inr ⟨0, by decide, by change (2 : Fin 11) ∈ nbr 0; decide⟩)
    have c : O 4 := i 4 (.inr ⟨6, by decide, by change (4 : Fin 11) ∈ nbr 6; decide⟩)
    have t : O 7 := i 7 (.inr ⟨6, by decide, by change (7 : Fin 11) ∈ nbr 6; decide⟩)
    have y : O 9 := i 9 (.inr ⟨6, by decide, by change (9 : Fin 11) ∈ nbr 6; decide⟩)
    have a : O 3 := by
      apply f 1 (by decide) w 3 (by change (3 : Fin 11) ∈ nbr 1; decide)
      intro j e ne
      change j ∈ nbr 1 at e
      simp [nbr] at e
      rcases e with rfl | rfl | rfl <;> first | assumption | contradiction
    have b : O 5 := by
      apply f 7 (by decide) t 5 (by change (5 : Fin 11) ∈ nbr 7; decide)
      intro j e ne
      change j ∈ nbr 7 at e
      simp [nbr] at e
      rcases e with rfl | rfl | rfl <;> first | assumption | contradiction
    have v : O 8 := by
      apply f 2 (by decide) x 8 (by change (8 : Fin 11) ∈ nbr 2; decide)
      intro j e ne
      change j ∈ nbr 2 at e
      simp [nbr] at e
      rcases e with rfl | rfl | rfl <;> first | assumption | contradiction
    have z : O 10 := by
      apply f 4 (by decide) c 10 (by change (10 : Fin 11) ∈ nbr 4; decide)
      intro j e ne
      change j ∈ nbr 4 at e
      simp [nbr] at e
      rcases e with rfl | rfl | rfl <;> first | assumption | contradiction
    intro j _
    fin_cases j <;> assumption

theorem single_branch : Branch (⊥ : SimpleGraph Unit) () 0 0 := by
  refine ⟨⟨by simp, by simp⟩, ⟨fun _ _ => .rfl⟩, ⟨∅, by simp, by simp⟩, ?_,
    fun _ _ => Nat.zero_le _, ⟨∅, rfl, ?_⟩⟩ <;> simp

theorem branches (k : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a : V),
      Fintype.card V = 12*k+11 ∧ Branch G a 2 (2*k+2) := by
  induction k with
  | zero => exact ⟨Fin 11, inferInstance, piece, 0, by simp, piece_branch⟩
  | succ k ih =>
    obtain ⟨W, fw, H, b, card, br⟩ := ih
    have l := link_branch (link_branch single_branch br) piece_branch
    rw [show 0+(2*k+2)+2 = 2*(k+1)+2 by omega] at l
    exact ⟨(Unit ⊕ W) ⊕ Fin 11, inferInstance, _, _, by simp [card]; omega, l⟩

theorem sharpness (ℓ : ℕ) (h : 2 ≤ ℓ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
    G.Connected ∧ Cubic G ∧ High G ∧ Fintype.card V = 12*ℓ - 2 ∧ gamma G = 2*ℓ := by
  classical
  obtain ⟨W, fw, H, b, card, br⟩ := branches (ℓ-2)
  have l := link_branch br piece_branch
  obtain ⟨c, e⟩ := branch_cubic l
  refine ⟨W ⊕ Fin 11, inferInstance, inferInstance, _, l.conn, c, l.high, ?_, ?_⟩
  · simp [card]; omega
  · rw [e]; omega

end PD
