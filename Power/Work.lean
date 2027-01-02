module
public import Power.Main
@[expose] public section
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

open scoped Classical
variable {O T : V → Prop} {D S A B K Z P : Finset V} {a b c p : V}

/-!
An eager cost semantics. One local query has fixed first-order syntax on vertex
tables (with counting). Loops over lists, saturation rounds and recursive calls
are charged separately. The value projections are checked against Scan.
-/
namespace Work
open Scan

structure Eval (α : Type) where
  value : α
  ticks : ℕ

variable {α : Type}

def search (l : List α) (f : α → Eval Bool) : Eval (Option α) :=
  ⟨l.find? (fun x => (f x).value), 1 + (l.map fun x => 1 + (f x).ticks).sum⟩

theorem search_cost (l : List α) (f : α → Eval Bool) {n : ℕ} (h : ∀ x, (f x).ticks ≤ n) :
    (search l f).ticks ≤ 1 + l.length * (1+n) := by
  induction l with
  | nil => simp [search]
  | cons a l ih =>
    simp only [search,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    have := h a
    omega

def iterate (f : Finset V → Finset V) (A : Finset V) : ℕ → Eval (Finset V)
  | 0 => ⟨A,1⟩
  | n+1 =>
    let t := iterate f A n
    ⟨f t.value,t.ticks+1⟩

theorem iter_spec (f : Finset V → Finset V) (A : Finset V) (n : ℕ) :
    iterate f A n = ⟨rounds f A n,n+1⟩ := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [iterate,ih,rounds]

variable [DecidableEq V]

def make (vs : List V) : ℕ → Eval (List (Finset V))
  | 0 => ⟨[∅],1⟩
  | k+1 =>
    let t := make vs k
    let l := t.value ++ vs.flatMap (fun a => t.value.map (insert a))
    ⟨l,t.ticks+l.length⟩

theorem make_spec (vs : List V) (k : ℕ) :
    (make vs k).value = candidates vs k ∧ (make vs k).ticks ≤ (k+1)*(vs.length+1)^k := by
  induction k with
  | zero => simp [make,candidates]
  | succ k ih =>
    have eq : make vs (k+1) = ⟨candidates vs (k+1),
        (make vs k).ticks + (candidates vs (k+1)).length⟩ := by
      simp only [make,candidates,ih.1]
    rw [eq]
    refine ⟨rfl,?_⟩
    dsimp only
    rw [candidates_size,Nat.succ_mul]
    exact Nat.add_le_add (ih.2.trans (Nat.mul_le_mul_left _ (by
      rw [pow_succ,Nat.mul_succ]; omega))) (le_refl _)

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V)

def observeE (I S : Finset V) := iterate (forceRound G) (I ∪ near G S) (Fintype.card V)

def partE (I D : Finset V) : Eval (Finset V) :=
  let p := search vs (fun v => ⟨decide (v ∈ D),1⟩)
  match p.value with
  | none => ⟨∅,p.ticks+1⟩
  | some a =>
    let t := iterate (spread G I) {a} (Fintype.card V)
    ⟨t.value,p.ticks+t.ticks⟩

def testE (I D S : Finset V) : Eval Bool :=
  let t := observeE G I S
  let K := D ∩ t.value
  ⟨decide (S ⊆ D ∧ S.card ≤ 2 ∧ 0 < K.card ∧
    6*S.card + boundary G I K (D \ t.value) ≤ K.card + 2), t.ticks+1⟩

def peelE (I D : Finset V) : Eval (Option (Finset V)) :=
  let l := make vs 2
  let t := search l.value (testE G I D)
  ⟨t.value,l.ticks+t.ticks⟩

/-- Charge one local query per entry of the list, also for short-circuited tests. -/
def every (l : List α) (P : α → Prop) [DecidablePred P] : Eval Bool :=
  ⟨decide (∀ a ∈ l, P a), l.length + 1⟩

def anyRow (l : List α) (P : α → Prop) [DecidablePred P] : Eval Bool :=
  ⟨decide (∃ a ∈ l, P a), l.length + 1⟩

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

def pickE (I D : Finset V) := search vs (checkE G vs I D)

def partBudget (n : ℕ) := 1 + n * 2 + (n+1)
def peelBudget (n : ℕ) := 3*(n+1)^2 + (1 + (n+1)^2 * (1+(n+1+1)))
def rowBudget (n : ℕ) := n+1 + 5*(n+1)^4 + 3*((n+1)^4+1) + 2
def pickBudget (n : ℕ) := 1 + n * (1+rowBudget n)

theorem obs (I S : Finset V) :
    observeE G I S = ⟨observe G I S,Fintype.card V + 1⟩ := iter_spec _ _ _

theorem part_cost (len : vs.length = Fintype.card V) (I D : Finset V) :
    (partE G vs I D).value = part G vs I D ∧
      (partE G vs I D).ticks ≤ partBudget (Fintype.card V) := by
  have cost := search_cost vs (fun v => (⟨decide (v ∈ D),1⟩ : Eval Bool)) (n := 1) (fun _ => le_rfl)
  rw [len] at cost
  simp only [partE,part,search,partBudget] at *
  cases vs.find? (fun v => decide (v ∈ D)) <;> simp [iter_spec,flood] <;> omega

theorem peel_cost (len : vs.length = Fintype.card V) (I D : Finset V) :
    (peelE G vs I D).value = peel G vs I D ∧
      (peelE G vs I D).ticks ≤ peelBudget (Fintype.card V) := by
  obtain ⟨eq,b⟩ := make_spec vs 2
  have h : ∀ S, (testE G I D S).ticks ≤ Fintype.card V + 1 + 1 := by
    intro S; simp only [testE,obs,le_refl]
  have cost := search_cost (candidates vs 2) _ h
  rw [candidates_size,len] at cost
  rw [len] at b
  simp only [peelE,eq]
  exact ⟨by simp only [search,testE,obs,peel]; rfl,Nat.add_le_add b cost⟩

theorem check_cost (len : vs.length = Fintype.card V) (I D : Finset V) (a : V) :
    (checkE G vs I D a).value = check G vs I D a ∧
      (checkE G vs I D a).ticks ≤ rowBudget (Fintype.card V) := by
  obtain ⟨eq,b⟩ := make_spec vs 4
  rw [len] at b
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [checkE,check,obs,eq,every,anyRow,decide_eq_true_eq]
  simp only [checkE,obs,every,anyRow,eq,candidates_size,len,rowBudget]
  omega

theorem pick_cost (len : vs.length = Fintype.card V) (I D : Finset V) :
    (pickE G vs I D).value = pick G vs I D ∧
      (pickE G vs I D).ticks ≤ pickBudget (Fintype.card V) := by
  have c := check_cost G vs len I D
  have cost := search_cost vs _ (fun a => (c a).2)
  rw [len] at cost
  exact ⟨by simp only [pickE,search,fun a => (c a).1,pick],cost⟩

def price (n : ℕ) := 3 + partBudget n + peelBudget n + pickBudget n + (n+1)

def budget (n : ℕ) := (4*n+1) * price n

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

theorem run_cost (len : vs.length = Fintype.card V) (k : ℕ) (I D : Finset V) :
    (runE G vs k I D).value = run (engine G vs) k I D ∧
    (runE G vs k I D).ticks ≤ (run (engine G vs) k I D).calls * price (Fintype.card V) := by
  induction k generalizing I D with
  | zero => simp [runE,run,price]; omega
  | succ n ih =>
    obtain ⟨p,c⟩ := pick_cost G vs len I D
    simp only [runE,run,p,engine]
    cases pick G vs I D with
    | none => simp only [Nat.one_mul,price]; exact ⟨trivial,by omega⟩
    | some a =>
      obtain ⟨eq,b⟩ := ih (observe G I {a}) (D \ observe G I {a})
      simp only [obs,eq,Nat.succ_mul]
      refine ⟨rfl,?_⟩
      unfold price engine at *
      omega

theorem solve_cost (len : vs.length = Fintype.card V) (k : ℕ) (I D : Finset V) :
    (solveE G vs k I D).value = solve (engine G vs) k I D ∧
    (solveE G vs k I D).ticks ≤ (solve (engine G vs) k I D).calls * price (Fintype.card V) := by
  induction k generalizing I D with
  | zero => simp [solveE,solve,price]; omega
  | succ n ih =>
    by_cases empty : D = ∅
    · simp [solveE,solve,empty,price]; omega
    obtain ⟨ce,cc⟩ := part_cost G vs len I D
    obtain ⟨pe,pc⟩ := peel_cost G vs len I (part G vs I D)
    obtain ⟨te,tc⟩ := ih I (D \ part G vs I D)
    simp only [solveE,solve,ite_eq_right empty,ce,pe,engine,te]
    cases peel G vs I (part G vs I D) with
    | none =>
      obtain ⟨eq,b⟩ := run_cost G vs len (n+1) I (part G vs I D)
      simp only [eq,Nat.add_mul,Nat.one_mul]
      refine ⟨rfl,?_⟩
      unfold price engine at *
      omega
    | some S =>
      obtain ⟨eq,b⟩ := ih (observe G I S) (part G vs I D \ observe G I S)
      simp only [obs,eq,Nat.add_mul,Nat.one_mul]
      refine ⟨rfl,?_⟩
      unfold price engine at *
      omega

def compute := solveE G vs (Fintype.card V) ∅ univ

theorem polynomial_time (conn : G.Connected) (r : Cubic G) (g : High G)
    (order : vs.Nodup) (all : ∀ x, x ∈ vs) :
    let o := compute G vs
    o.value = algorithm G vs ∧ Dominates G o.value.seeds ∧
      o.value.seeds.card ≤ (Fintype.card V + 2)/6 ∧ o.ticks ≤ budget (Fintype.card V) := by
  have len : vs.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup order,
      show vs.toFinset = univ by ext; simp [all],card_univ]
  obtain ⟨eq,c⟩ := solve_cost G vs len (Fintype.card V) ∅ univ
  obtain ⟨h,b,d⟩ := upper conn r g vs all
  have e : (compute G vs).value = algorithm G vs := eq
  dsimp only
  rw [e]
  exact ⟨rfl,h,b,c.trans (Nat.mul_le_mul_right _ d)⟩

end Work
end PD
