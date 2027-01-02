module
public import Power.Algorithm
@[expose] public section

/-!
Use n inflationary rounds both for forcing and for component searches. Lists of
candidate sets allow repetitions. The insertion recurrence enumerates every set
of size at most k using exactly (n+1)^k entries on a list of length n.
-/
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

open scoped Classical
variable {O T : V → Prop} {D S A B K Z P : Finset V} {a b c p : V}

namespace Scan

variable [Fintype V] [DecidableEq V]

def rounds (step : Finset V → Finset V) (A : Finset V) : ℕ → Finset V
  | 0 => A
  | k+1 => step (rounds step A k)

omit [DecidableEq V] in
theorem saturate (step : Finset V → Finset V) (up : ∀ B, B ⊆ step B) (A : Finset V) :
    let C := rounds step A (Fintype.card V)
    A ⊆ C ∧ step C ⊆ C := by
  have h : ∀ n, A ⊆ rounds step A n ∧
      (step (rounds step A n) ⊆ rounds step A n ∨ n ≤ (rounds step A n).card) := by
    intro n
    induction n with
    | zero => exact ⟨Subset.refl _,.inr (Nat.zero_le _)⟩
    | succ n ih =>
      rw [rounds]
      refine ⟨ih.1.trans (up _),?_⟩
      by_cases sub : step (rounds step A n) ⊆ rounds step A n
      · rw [Subset.antisymm sub (up _)]
        exact .inl sub
      have strict := card_lt_card (show rounds step A n ⊂ step (rounds step A n) from ⟨up _,sub⟩)
      have := ih.2.resolve_left sub
      exact .inr (by omega)
  obtain ⟨sub,b⟩ := h (Fintype.card V)
  refine ⟨sub,?_⟩
  rcases b with b|b
  · exact b
  exact (eq_of_subset_of_card_le (up _) ((card_le_univ _).trans b)).ge

omit [Fintype V] [DecidableEq V] in
theorem invariant (step : Finset V → Finset V) (A : Finset V) (P : V → Prop)
    (init : ∀ a ∈ A, P a) (keep : ∀ B, (∀ b ∈ B, P b) → ∀ x ∈ step B, P x)
    (n : ℕ) : ∀ x ∈ rounds step A n, P x := by
  induction n with
  | zero => exact init
  | succ _ ih => exact keep _ ih

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def near (S : Finset V) := univ.filter (fun x => x ∈ S ∨ ∃ y ∈ S, G.Adj y x)

def forceRound (B : Finset V) := univ.filter (fun y =>
  y ∈ B ∨ ∃ x ∈ B, G.Adj x y ∧ ∀ z, G.Adj x z → z ≠ y → z ∈ B)

def observe (I S : Finset V) :=
  rounds (forceRound G) (I ∪ near G S) (Fintype.card V)

@[simp] theorem near_iff (S : Finset V) (x : V) : x ∈ near G S ↔ Sees G S x := by
  simp [near,Sees]

theorem observe_eq (I S : Finset V) : pred (observe G I S) = Advance G (pred I) S := by
  have up : ∀ B, B ⊆ forceRound G B := fun _ _ m => mem_filter.mpr ⟨mem_univ _,.inl m⟩
  obtain ⟨sub,fix⟩ := saturate _ up (I ∪ near G S)
  funext a
  apply propext
  constructor
  · apply invariant (forceRound G) (I ∪ near G S) (Advance G (pred I) S)
    · intro x m
      exact .start ((mem_union.mp m).imp_right (near_iff G S x).mp)
    intro B ih y hy
    rcases (mem_filter.mp hy).2 with h|⟨x,hx,xy,zs⟩
    · exact ih _ h
    exact .force (ih _ hx) xy (fun z e n => ih _ (zs z e n))
  apply seen_le
  · intro x hx y e j
    exact fix (mem_filter.mpr ⟨mem_univ _,.inr ⟨x,hx,e,j⟩⟩)
  · intro x h
    exact sub (mem_union.mpr (h.imp_right (near_iff G S x).mpr))

def related (I : Finset V) (x y : V) : Prop :=
  x ∉ I ∧ y ∉ I ∧ x ≠ y ∧ (G.Adj x y ∨ ∃ p ∈ I, G.Adj x p ∧ G.Adj y p)

instance relDec (I : Finset V) (x y : V) : Decidable (related G I x y) :=
  inferInstanceAs (Decidable (x ∉ I ∧ y ∉ I ∧ x ≠ y ∧
    (G.Adj x y ∨ ∃ p ∈ I, G.Adj x p ∧ G.Adj y p)))

def spread (I B : Finset V) := univ.filter fun y => y ∈ B ∨ ∃ x ∈ B, related G I x y

def flood (I : Finset V) (a : V) :=
  rounds (spread G I) {a} (Fintype.card V)

theorem flood_spec (I D : Finset V) (reg : Region G (pred I) D) (ha : a ∈ D) :
    flood G I a ⊆ D ∧ Component G (pred I) (flood G I a) := by
  have up : ∀ B, B ⊆ spread G I B := fun _ _ h => mem_filter.mpr ⟨mem_univ _,.inl h⟩
  obtain ⟨sub,fix⟩ := saturate _ up {a}
  have h : a ∈ flood G I a := sub (mem_singleton_self a)
  have small : ∀ B, Region G (pred I) B → a ∈ B → flood G I a ⊆ B := by
    intro B rg ab x hx
    refine invariant (spread G I) {a} (fun i => i ∈ B) (by simpa) ?_ _ x hx
    intro C ih j hj
    rcases (mem_filter.mp hj).2 with m|⟨i,mi,e⟩
    · exact ih _ m
    exact rg.stay _ (ih _ mi) _ e
  have fd := small _ reg ha
  refine ⟨fd,⟨fun _ m => reg.free _ (fd m),?_⟩,⟨a,h⟩,?_⟩
  · intro x hx y e
    exact fix (mem_filter.mpr ⟨mem_univ _,.inr ⟨x,hx,e⟩⟩)
  intro B _ live rg
  by_cases ab : a ∈ B
  · exact small B rg ab
  obtain ⟨x,hx⟩ := live
  rename_i subB
  have out : ∀ y ∈ flood G I a, y ∉ B := by
    refine invariant _ _ (fun j => j ∉ B) (by simpa) ?_ _
    intro C ih j hj
    rcases (mem_filter.mp hj).2 with m|⟨i,mi,e⟩
    · exact ih _ m
    exact fun bj => ih i mi (rg.stay _ bj _ (R.rev (G := G) (O := pred I) e))
  exact (out x (subB hx) hx).elim

def part (vs : List V) (I D : Finset V) :=
  match vs.find? (fun v => decide (v ∈ D)) with
  | none => ∅
  | some a => flood G I a

theorem part_spec (vs : List V) (all : ∀ x, x ∈ vs) (I D : Finset V)
    (reg : Region G (pred I) D) (live : D.Nonempty) :
    part G vs I D ⊆ D ∧ Component G (pred I) (part G vs I D) := by
  unfold part
  cases h : vs.find? (fun v => decide (v ∈ D)) with
  | none =>
    obtain ⟨a,ha⟩ := live
    exact (List.find?_eq_none.mp h a (all a) (decide_eq_true ha)).elim
  | some a => exact flood_spec G _ _ reg (by simpa using List.find?_some h)

def candidates (vs : List V) : ℕ → List (Finset V)
  | 0 => [∅]
  | k+1 =>
    let prev := candidates vs k
    prev ++ vs.flatMap fun a => prev.map (insert a)

omit [Fintype V] in
theorem candidate_mem (vs : List V) (all : ∀ x, x ∈ vs) (k : ℕ) (A : Finset V)
    (small : A.card ≤ k) : A ∈ candidates vs k := by
  induction k generalizing A with
  | zero => simp [candidates,card_eq_zero.mp (show A.card = 0 by omega)]
  | succ k ih =>
    simp only [candidates,List.mem_append,List.mem_flatMap,List.mem_map]
    rcases A.eq_empty_or_nonempty with h|⟨a,ha⟩
    · exact .inl (ih A (by simp [h]))
    exact .inr ⟨a,all a,A.erase a,ih _ (by rw [card_erase_of_mem ha]; omega),insert_erase ha⟩

omit [Fintype V] in
theorem candidates_size (vs : List V) (k : ℕ) :
    (candidates vs k).length = (vs.length+1)^k := by
  induction k with
  | zero => simp [candidates]
  | succ k ih =>
    have len : ∀ l : List V, (l.flatMap (fun a => (candidates vs k).map (insert a))).length =
        l.length * (candidates vs k).length := by
      intro l
      induction l with
      | nil => simp
      | cons a l h => simp [h,Nat.succ_mul,Nat.add_comm]
    simp only [candidates,List.length_append,len,ih,pow_succ,Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_comm vs.length, Nat.add_comm]

end Scan
end PD
