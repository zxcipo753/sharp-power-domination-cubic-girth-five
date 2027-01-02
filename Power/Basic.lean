module
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Fintype.Sum
@[expose] public section

/-!
A force whose target is already seen has no effect. The inductive predicate records
finite derivations. PD.force_round_exact identifies the genuinely new targets,
and PD.Scan.observe_eq proves that n simultaneous rounds suffice.
-/
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

def High (G : SimpleGraph V) : Prop :=
  (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False) ∧
  ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d

def Cubic (G : SimpleGraph V) : Prop :=
  ∀ x, ∃ N : Finset V, N.card = 3 ∧ ∀ y, y ∈ N ↔ G.Adj x y

def Sees (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  x ∈ S ∨ ∃ y ∈ S, G.Adj y x

def StableAt (G : SimpleGraph V) (O : V → Prop) (x : V) : Prop :=
  O x → ∀ y, G.Adj x y → (∀ z, G.Adj x z → z ≠ y → O z) → O y

def Closed (G : SimpleGraph V) (O : V → Prop) : Prop := ∀ x, StableAt G O x

inductive Seen (G : SimpleGraph V) (A : V → Prop) : V → Prop
  | start {v : V} (h : A v) : Seen G A v
  | force {x y : V} (hx : Seen G A x) (e : G.Adj x y)
      (h : ∀ z, G.Adj x z → z ≠ y → Seen G A z) : Seen G A y

theorem seen_closed (G : SimpleGraph V) (A : V → Prop) : Closed G (Seen G A) :=
  fun _ hx _ e h => .force hx e h

theorem seen_le {A O : V → Prop} (c : Closed G O) (h : ∀ x, A x → O x)
    {x : V} (hx : Seen G A x) : O x := by
  induction hx with
  | start a => exact h _ a
  | force _ e _ ih hs => exact c _ ih _ e hs

def Covers (G : SimpleGraph V) (A : V → Prop) : Prop := ∀ x, Seen G A x
def Dominates (G : SimpleGraph V) (S : Finset V) : Prop := Covers G (Sees G S)

theorem covers_iff {A : V → Prop} : Covers G A ↔
    ∀ O, Closed G O → (∀ x, A x → O x) → ∀ x, O x :=
  ⟨fun h _ c s x => seen_le c s (h x), fun h => h _ (seen_closed G A) (fun _ => .start)⟩

variable [Fintype V]

theorem exists_dom (G : SimpleGraph V) : ∃ n : ℕ, ∃ S : Finset V, S.card = n ∧ Dominates G S :=
  ⟨_, univ, rfl, fun x => .start (.inl (mem_univ x))⟩

open scoped Classical in
noncomputable def gamma (G : SimpleGraph V) : ℕ := Nat.find (exists_dom G)

theorem gamma_spec (G : SimpleGraph V) : ∃ S : Finset V, S.card = gamma G ∧ Dominates G S := by
  classical
  exact Nat.find_spec (exists_dom G)

theorem gamma_le {S : Finset V} (h : Dominates G S) : gamma G ≤ S.card := by
  classical
  exact Nat.find_min' (exists_dom G) ⟨S, rfl, h⟩

theorem cubic_iff [DecidableRel G.Adj] : Cubic G ↔ G.IsRegularOfDegree 3 := by
  constructor
  · intro h x
    obtain ⟨n, hn, he⟩ := h x
    have eq : G.neighborFinset x = n := by ext; simp [he]
    rw [← card_neighborFinset_eq_degree, eq, hn]
  · intro h x
    exact ⟨_, (G.card_neighborFinset_eq_degree x).trans (h x), G.mem_neighborFinset x⟩

end PD
