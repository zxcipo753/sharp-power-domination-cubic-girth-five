module
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
/-! # Power domination in cubic graphs of girth at least five
Wu and Peng, Theorem 1 through Lemma 4. Theorem 1 counts eager table operations
in PD.Work.compute. The reference search in PD.algorithm can enumerate all vertex
subsets. The bound gives no estimate of compiled running time. -/

namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

/-- No triangles, and every closed four-step walk repeats an opposite vertex. -/
def High (G : SimpleGraph V) : Prop :=
  (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False) ∧
  ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d
/-- Every vertex has exactly three neighbors. -/
def Cubic (G : SimpleGraph V) : Prop :=
  ∀ x, ∃ N : Finset V, N.card = 3 ∧ ∀ y, y ∈ N ↔ G.Adj x y
/-- Membership in the closed neighborhood of the seeds. -/
def Sees (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  x ∈ S ∨ ∃ y ∈ S, G.Adj y x
/-- An observed vertex has no legal force to a new target. -/
def StableAt (G : SimpleGraph V) (O : V → Prop) (x : V) : Prop :=
  O x → ∀ y, G.Adj x y → (∀ z, G.Adj x z → z ≠ y → O z) → O y
/-- The observed set is closed under forcing. -/
def Closed (G : SimpleGraph V) (O : V → Prop) : Prop := ∀ x, StableAt G O x
/-- Finite derivations from initial observations by the unique remaining neighbor rule. -/
inductive Seen (G : SimpleGraph V) (A : V → Prop) : V → Prop
  | start {v : V} (h : A v) : Seen G A v
  | force {x y : V} (hx : Seen G A x) (e : G.Adj x y)
      (h : ∀ z, G.Adj x z → z ≠ y → Seen G A z) : Seen G A y
/-- Forcing from the initial observations reaches all vertices. -/
def Covers (G : SimpleGraph V) (A : V → Prop) : Prop := ∀ x, Seen G A x
/-- The seed neighborhood covers the graph under forcing. -/
def Dominates (G : SimpleGraph V) (S : Finset V) : Prop := Covers G (Sees G S)

section
variable [Fintype V]
/-- Taking every vertex as a seed witnesses existence of a feasible size. -/
theorem exists_dom (G : SimpleGraph V) : ∃ n : ℕ, ∃ S : Finset V, S.card = n ∧ Dominates G S :=
  ⟨_, univ, rfl, fun x => .start (.inl (mem_univ x))⟩
open scoped Classical in
/-- The least cardinality of a power dominating set. -/
noncomputable def gamma (G : SimpleGraph V) : ℕ := Nat.find (exists_dom G)
end

/-- A nonempty set such that every adjacent outside vertex has at least two neighbors in it. -/
def Fort (G : SimpleGraph V) (F : Finset V) : Prop :=
  F.Nonempty ∧ ∀ p, p ∉ F → ∀ x ∈ F, G.Adj p x → ∃ y ∈ F, y ≠ x ∧ G.Adj p y
/-- The vertex and all its neighbors are observed. -/
def Interior (G : SimpleGraph V) (O : V → Prop) (x : V) : Prop :=
  O x ∧ ∀ y, G.Adj x y → O y
/-- Closure under forces and an observed neighbor for each observed vertex. -/
def Sound (G : SimpleGraph V) (O : V → Prop) : Prop :=
  Closed G O ∧ ∀ x, O x → ∃ y, O y ∧ G.Adj x y
/-- Closure after adding one seed to the current observations. -/
def Move (G : SimpleGraph V) (O : V → Prop) (a x : V) : Prop :=
  Seen G (fun y => O y ∨ y = a ∨ G.Adj a y) x
open scoped Classical in
/-- Unobserved ports, the unobserved neighbors outside the fort. -/
noncomputable def missing (G : SimpleGraph V) (F : Finset V) (O : V → Prop) [Fintype V] :
    Finset V := univ.filter fun p => p ∉ F ∧ (∃ a ∈ F, G.Adj a p) ∧ ¬ O p
/-- No two labels in the fort are adjacent. -/
def Independent (G : SimpleGraph V) (F : Finset V) :=
  ∀ a ∈ F, ∀ b ∈ F, ¬ G.Adj a b

/-- Two distinct unobserved vertices are joined directly or via a common observed neighbor. -/
def R (G : SimpleGraph V) (O : V → Prop) (a b : V) : Prop :=
  ¬ O a ∧ ¬ O b ∧ a ≠ b ∧ (G.Adj a b ∨ ∃ p, O p ∧ G.Adj a p ∧ G.Adj b p)
/-- An unobserved vertex set closed under residual adjacency. -/
structure Region (G : SimpleGraph V) (O : V → Prop) (D : Finset V) : Prop where
  free : ∀ x ∈ D, ¬ O x
  stay : ∀ x ∈ D, ∀ y, R G O x y → y ∈ D
/-- An inclusion-minimal nonempty region. -/
structure Component (G : SimpleGraph V) (O : V → Prop) (D : Finset V) : Prop
    extends Region G O D where
  live : D.Nonempty
  minimal : ∀ A ⊆ D, A.Nonempty → Region G O A → D ⊆ A
/-- Closure after adjoining the closed neighborhood of the additional seeds. -/
def Advance (G : SimpleGraph V) (O : V → Prop) (S : Finset V) :=
  Seen G (fun x => O x ∨ Sees G S x)
/-- Seeds in the specified region suffice to observe it. -/
def Solves (G : SimpleGraph V) (O : V → Prop) (D S : Finset V) : Prop :=
  S ⊆ D ∧ ∀ x ∈ D, Advance G O S x
/-- A regional solution with six times the seed count at most the order plus two. -/
def Bound (G : SimpleGraph V) (O : V → Prop) (D : Finset V) : Prop :=
  ∃ S, Solves G O D S ∧ 6*S.card ≤ D.card + 2

/-- Neighbor lists of the piece J in the order h, w, x, a, c, b, d, t, v, y, z. -/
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
theorem piece_symm : Std.Symm (fun x y : Fin 11 => y ∈ nbr x) := by sorry
/-- No vertex of J lists itself as a neighbor. -/
theorem piece_loopless : Std.Irrefl (fun x y : Fin 11 => y ∈ nbr x) := by sorry
/-- The eleven-vertex graph J of Figure 1, rooted at vertex zero. -/
def piece : SimpleGraph (Fin 11) where
  Adj x y := y ∈ nbr x
  symm := piece_symm
  loopless := piece_loopless
/-- An injective edge-preserving copy of J inside the component. -/
def CopyIn (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∃ f : Fin 11 ↪ V, (∀ i, f i ∈ D) ∧ ∀ i j, piece.Adj i j → G.Adj (f i) (f j)

/-- The returned seeds and the count of solver and run calls. -/
structure Output (V : Type) where
  seeds : Finset V
  calls : ℕ

open scoped Classical
namespace Scan
variable [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
/-- Closed neighborhood computed over the finite vertex set. -/
def near (S : Finset V) := univ.filter (fun x => x ∈ S ∨ ∃ y ∈ S, G.Adj y x)
/-- Keep the observed set and add all targets of simultaneous forces. -/
def forceRound (B : Finset V) := univ.filter (fun y =>
  y ∈ B ∨ ∃ x ∈ B, G.Adj x y ∧ ∀ z, G.Adj x z → z ≠ y → z ∈ B)
/-- Residual adjacency for an observed set given as a finite table. -/
def related (I : Finset V) (x y : V) : Prop :=
  x ∉ I ∧ y ∉ I ∧ x ≠ y ∧ (G.Adj x y ∨ ∃ p ∈ I, G.Adj x p ∧ G.Adj y p)
/-- Decide residual adjacency using the supplied vertex and edge decisions. -/
instance relDec (I : Finset V) (x y : V) : Decidable (related G I x y) :=
  inferInstanceAs (Decidable (x ∉ I ∧ y ∉ I ∧ x ≠ y ∧
    (G.Adj x y ∨ ∃ p ∈ I, G.Adj x p ∧ G.Adj y p)))
/-- Expand the current set by one residual step. -/
def spread (I B : Finset V) := univ.filter fun y => y ∈ B ∨ ∃ x ∈ B, related G I x y
/-- Count residual incidences from the gain to the remainder. -/
def boundary (I K B : Finset V) : ℕ :=
  ∑ x ∈ K, (B.filter (related G I x)).card
/-- The ports of a label set outside the observation table. -/
def ports (I F : Finset V) := (near G F \ F) \ I
/-- The interior of the observation table. -/
def internal (T : Finset V) := T.filter fun a => ∀ b, G.Adj a b → b ∈ T
/-- A four-vertex fort contained in the specified region. -/
def eligible (D F : Finset V) : Prop :=
  F ⊆ D ∧ F.card = 4 ∧
    ∀ p, p ∉ F → ∀ x ∈ F, G.Adj p x → ∃ y ∈ F, y ≠ x ∧ G.Adj p y
/-- Decide fort eligibility by finite vertex tests. -/
instance eligibleDec (D F : Finset V) : Decidable (eligible G D F) :=
  inferInstanceAs (Decidable (F ⊆ D ∧ F.card = 4 ∧
    ∀ p, p ∉ F → ∀ x ∈ F, G.Adj p x → ∃ y ∈ F, y ≠ x ∧ G.Adj p y))
end Scan

namespace Work
open Scan
/-- A result with an abstract tick count for eager scans and finite table operations. -/
structure Eval (α : Type) where
  value : α
  ticks : ℕ
variable {α : Type}
/-- Return the first success, charging the test and one tick for every row plus setup. -/
def search (l : List α) (f : α → Eval Bool) : Eval (Option α) :=
  ⟨l.find? (fun x => (f x).value), 1 + (l.map fun x => 1 + (f x).ticks).sum⟩
/-- Iterate a table update, charging one tick per round plus setup. -/
def iterate (f : Finset V → Finset V) (A : Finset V) : ℕ → Eval (Finset V)
  | 0 => ⟨A,1⟩
  | n+1 =>
    let t := iterate f A n
    ⟨f t.value,t.ticks+1⟩

variable [DecidableEq V]
/-- Materialize candidate lists from the previous arity, retaining duplicates. -/
def make (vs : List V) : ℕ → Eval (List (Finset V))
  | 0 => ⟨[∅],1⟩
  | k+1 =>
    let t := make vs k
    let l := t.value ++ vs.flatMap (fun a => t.value.map (insert a))
    ⟨l,t.ticks+l.length⟩

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V)
/-- Adjoin the seed neighborhood and run as many forcing rounds as there are vertices. -/
def observeE (I S : Finset V) := iterate (forceRound G) (I ∪ near G S) (Fintype.card V)
/-- Find the first remaining vertex and flood its residual component. -/
def partE (I D : Finset V) : Eval (Finset V) :=
  let p := search vs (fun v => ⟨decide (v ∈ D),1⟩)
  match p.value with
  | none => ⟨∅,p.ticks+1⟩
  | some a =>
    let t := iterate (spread G I) {a} (Fintype.card V)
    ⟨t.value,p.ticks+t.ticks⟩
/-- Test a split by checking the gain and the cut cost for at most two seeds. -/
def testE (I D S : Finset V) : Eval Bool :=
  let t := observeE G I S
  let K := D ∩ t.value
  ⟨decide (S ⊆ D ∧ S.card ≤ 2 ∧ 0 < K.card ∧
    6*S.card + boundary G I K (D \ t.value) ≤ K.card + 2), t.ticks+1⟩
/-- Search the arity-two list for a split. -/
def peelE (I D : Finset V) : Eval (Option (Finset V)) :=
  let l := make vs 2
  let t := search l.value (testE G I D)
  ⟨t.value,l.ticks+t.ticks⟩

/-- Universal test charged for the entire list and one setup tick. -/
def every (l : List α) (P : α → Prop) [DecidablePred P] : Eval Bool :=
  ⟨decide (∀ a ∈ l, P a), l.length + 1⟩
/-- Existential test with the same full scan charge. -/
def anyRow (l : List α) (P : α → Prop) [DecidablePred P] : Eval Bool :=
  ⟨decide (∃ a ∈ l, P a), l.length + 1⟩
/-- Test a seed for completion or sufficient progress using three arity-four scans. -/
def checkE (I D : Finset V) (a : V) : Eval Bool :=
  let t := observeE G I {a}
  let T := t.value
  let K := D ∩ T
  let J := internal G T
  let l := make vs 4
  let finish := anyRow l.value fun F => eligible G D F ∧ near G F ⊆ J
  let hard := every l.value fun F => eligible G D F → 4 ≤ (ports G I F).card
  let safe := every l.value fun F => eligible G (D \ T) F → (ports G T F).card ≠ 0
  ⟨decide (a ∈ D ∧ (finish.value = true ∨ (hard.value = true ∧
    (I = ∅ ∨ (6 ≤ K.card ∧ 2 ≤ (D ∩ J).card ∧ (K.card = 6 → safe.value = true)))))),
    t.ticks + l.ticks + finish.ticks + hard.ticks + safe.ticks + 2⟩
/-- Search the input order for an acceptable seed. -/
def pickE (I D : Finset V) := search vs (checkE G vs I D)

/-- Use single seeds on the entire remaining region until the run stops. -/
def runE : ℕ → Finset V → Finset V → Eval (Output V)
  | 0, _, _ => ⟨⟨∅,1⟩,1⟩
  | n+1, I, D =>
    let p := pickE G vs I D
    match p.value with
    | none => ⟨⟨∅,1⟩,p.ticks+1⟩
    | some a =>
      let t := observeE G I {a}
      let sub := runE n t.value (D \ t.value)
      ⟨⟨{a} ∪ sub.value.seeds,sub.value.calls+1⟩,p.ticks+t.ticks+sub.ticks+2⟩

/-- Solve a component by a split or a run, then combine its seeds with the rest. -/
def solveE : ℕ → Finset V → Finset V → Eval (Output V)
  | 0, _, _ => ⟨⟨∅,1⟩,1⟩
  | n+1, I, D =>
    if D = ∅ then ⟨⟨∅,1⟩,1⟩ else
    let c := partE G vs I D
    let tail := solveE n I (D \ c.value)
    let p := peelE G vs I c.value
    let block := match p.value with
      | none => runE G vs (n+1) I c.value
      | some S =>
        let t := observeE G I S
        let sub := solveE n t.value (c.value \ t.value)
        (⟨⟨S ∪ sub.value.seeds,sub.value.calls⟩,sub.ticks+t.ticks⟩ : Eval (Output V))
    ⟨⟨block.value.seeds ∪ tail.value.seeds,1+block.value.calls+tail.value.calls⟩,
      3+c.ticks+p.ticks+block.ticks+tail.ticks⟩
/-- Start from no observations, all vertices and fuel equal to the graph order. -/
def compute := solveE G vs (Fintype.card V) ∅ univ
end Work

variable {F : Finset V} {O : V → Prop} {D : Finset V}

/-- Theorem 1. Every vertex order gives a power dominating set within the bound and the
stated tick budget. Equality occurs at order 12ℓ − 2 for every ℓ ≥ 2. -/
theorem sharp_bound :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → Cubic G → High G →
      6 * gamma G ≤ Fintype.card V + 2 ∧
      ∀ vs : List V, vs.Nodup → (∀ x, x ∈ vs) →
        let o := Work.compute G vs
        Dominates G o.value.seeds ∧ o.value.seeds.card ≤ (Fintype.card V + 2)/6 ∧
          o.ticks ≤ 160 * (Fintype.card V + 1)^6) ∧
    (∀ ℓ : ℕ, 2 ≤ ℓ → ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      G.Connected ∧ Cubic G ∧ High G ∧ Fintype.card V = 12*ℓ - 2 ∧ gamma G = 2*ℓ) := by sorry

/-- Proposition 2. The relative seed bound in every residual component of a sound state. -/
theorem component_bound [Fintype V] [DecidableEq V] (conn : G.Connected)
    (r : Cubic G) (g : High G) (s : Sound G O) (c : Component G O D) : Bound G O D := by sorry

/-- Lemma 3. For a fort of four unobserved labels, one unobserved seed in its closed
neighborhood makes that neighborhood interior if at most three ports are missing,
or if exactly four are missing and the labels are independent. -/
theorem finish [Fintype V] [DecidableEq V] (g : High G) (r : Cubic G) (s : Sound G O)
    (f : Fort G F) (k : F.card = 4) (un : ∀ a ∈ F, ¬ O a)
    (lim : (missing G F O).card ≤ 3 ∨ (Independent G F ∧ (missing G F O).card = 4)) :
    ∃ t, Sees G F t ∧ ¬ O t ∧ ∀ p, Sees G F p → Interior G (Move G O t) p := by sorry

/-- Lemma 4. A component containing a four-label fort with one missing port or a copy of J
satisfies the relative bound assuming it for all smaller components at every sound state. -/
theorem exit_lemma [Fintype V] (g : High G) (r : Cubic G) (s : Sound G O)
    (c : Component G O D)
    (ih : ∀ T : V → Prop, Sound G T → ∀ A, Component G T A → A.card < D.card → Bound G T A)
    (pieceIn : (∃ F ⊆ D, Fort G F ∧ F.card = 4 ∧ (missing G F O).card = 1) ∨ CopyIn G D) :
    Bound G O D := by sorry
end PD
