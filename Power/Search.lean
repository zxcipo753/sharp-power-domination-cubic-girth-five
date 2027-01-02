module
public import Power.Flood
@[expose] public section

/-!
Concrete searches over the input vertex list. Test all sets of size at most two
for a peel. A single-vertex test uses only lists of sets of size at most four.
-/
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

open scoped Classical
variable {O T : V → Prop} {D S A B K Z P : Finset V} {a b c p : V}

namespace Scan

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def boundary (I K B : Finset V) : ℕ :=
  ∑ x ∈ K, (B.filter (related G I x)).card

def test (I D S : Finset V) : Bool :=
  let T := observe G I S
  let K := D ∩ T
  decide (S ⊆ D ∧ S.card ≤ 2 ∧ 0 < K.card ∧
    6*S.card + boundary G I K (D \ T) ≤ K.card + 2)

def peel (vs : List V) (I D : Finset V) : Option (Finset V) :=
  (candidates vs 2).find? (test G I D)

omit [Fintype V] in
theorem diff (I D : Finset V) : D ∩ I = gain D (pred I) := by
  ext; simp [pred]

omit [Fintype V] in
theorem boundary_eq (I K B : Finset V) : boundary G I K B = edges G (pred I) K B := by
  apply sum_congr rfl
  intro x _
  apply congrArg Finset.card
  ext y
  simp [related,R,pred]

theorem test_eq (I D S : Finset V) : test G I D S = true ↔ Peel G (pred I) D S := by
  simp only [test,decide_eq_true_eq,boundary_eq,diff,rest_pred,observe_eq,Peel,card_pos]

theorem peel_spec (vs : List V) (all : ∀ x, x ∈ vs) (I D : Finset V) :
    match peel G vs I D with
    | some S => Peel G (pred I) D S
    | none => ¬ Splits G (pred I) D := by
  unfold peel
  cases eq : (candidates vs 2).find? (test G I D) with
  | some S => exact (test_eq G I D S).mp (List.find?_some eq)
  | none =>
    rintro ⟨S,h⟩
    exact List.find?_eq_none.mp eq S (candidate_mem vs all 2 S h.2.1) ((test_eq G I D S).mpr h)

def ports (I F : Finset V) := (near G F \ F) \ I
def internal (T : Finset V) := T.filter fun a => ∀ b, G.Adj a b → b ∈ T

def eligible (D F : Finset V) : Prop :=
  F ⊆ D ∧ F.card = 4 ∧
    ∀ p, p ∉ F → ∀ x ∈ F, G.Adj p x → ∃ y ∈ F, y ≠ x ∧ G.Adj p y

instance eligibleDec (D F : Finset V) : Decidable (eligible G D F) :=
  inferInstanceAs (Decidable (F ⊆ D ∧ F.card = 4 ∧
    ∀ p, p ∉ F → ∀ x ∈ F, G.Adj p x → ∃ y ∈ F, y ≠ x ∧ G.Adj p y))

def check (vs : List V) (I D : Finset V) (a : V) : Bool :=
  let T := observe G I {a}
  let K := D ∩ T
  let J := internal G T
  let L := candidates vs 4
  decide (a ∈ D ∧ ((∃ F ∈ L, eligible G D F ∧ near G F ⊆ J) ∨
    ((∀ F ∈ L, eligible G D F → 4 ≤ (ports G I F).card) ∧
    (I = ∅ ∨ (6 ≤ K.card ∧ 2 ≤ (D ∩ J).card ∧
      (K.card = 6 → ∀ F ∈ L, eligible G (D \ T) F → (ports G T F).card ≠ 0))))))

def pick (vs : List V) (I D : Finset V) :=
  vs.find? (check G vs I D)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem missing_mem (I F : Finset V) (a : V) :
    a ∈ missing G F (pred I) ↔ a ∉ F ∧ (∃ b ∈ F, G.Adj b a) ∧ a ∉ I := by
  unfold missing; rw [mem_filter]; simp [pred]

theorem ports_eq (I F : Finset V) : ports G I F = missing G F (pred I) := by
  ext; simp [ports,Sees,missing_mem]; tauto

theorem internal_iff (T : Finset V) (a : V) : a ∈ internal G T ↔ Interior G (pred T) a := by
  simp [internal,Interior,pred]

theorem internal_eq (D T : Finset V) : D ∩ internal G T = insideSet G D (pred T) := by
  ext; simp [internal_iff]

omit [Fintype V] [DecidableEq V] in
theorem empty_iff (I : Finset V) : I = ∅ ↔ ∀ x, ¬ pred I x := by
  simp [pred,eq_empty_iff_forall_notMem]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem eligible_iff (D F : Finset V) :
    eligible G D F ↔ F ⊆ D ∧ Fort G F ∧ F.card = 4 := by
  unfold eligible Fort
  exact ⟨fun h => ⟨h.1,⟨card_pos.mp (by rw [h.2.1]; decide),h.2.2⟩,h.2.1⟩,
    fun h => ⟨h.1,h.2.2,h.2.1.2⟩⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem scan_all (vs : List V) (all : ∀ x, x ∈ vs) (D : Finset V) (p : Finset V → Prop) :
    (∀ F ∈ candidates vs 4, eligible G D F → p F) ↔
    ∀ F ⊆ D, Fort G F → F.card = 4 → p F := by
  simp only [eligible_iff]
  exact ⟨fun h F sub f k => h F (candidate_mem vs all 4 F k.le) ⟨sub,f,k⟩,
    fun h F _ m => h F m.1 m.2.1 m.2.2⟩

theorem scan_any (vs : List V) (all : ∀ x, x ∈ vs) (D T : Finset V) :
    (∃ F ∈ candidates vs 4, eligible G D F ∧ near G F ⊆ internal G T) ↔
    ∃ F ⊆ D, Fort G F ∧ F.card = 4 ∧ ∀ p, Sees G F p → Interior G (pred T) p := by
  constructor
  · rintro ⟨F,_,h,q⟩
    obtain ⟨sub,f,k⟩ := (eligible_iff G D F).mp h
    exact ⟨F,sub,f,k,fun x m => (internal_iff G T x).mp (q ((near_iff G F x).mpr m))⟩
  rintro ⟨F,sub,f,k,q⟩
  exact ⟨F,candidate_mem vs all _ F k.le,(eligible_iff G D F).mpr ⟨sub,f,k⟩,
    fun x m => (internal_iff G T x).mpr (q x ((near_iff G F x).mp m))⟩

theorem check_eq (vs : List V) (all : ∀ x, x ∈ vs) (I D : Finset V) (a : V) :
    check G vs I D a = true ↔ Good G (pred I) D a := by
  simp only [check,decide_eq_true_eq,scan_any G vs all,scan_all G vs all,ports_eq,
    internal_eq]
  simp only [diff,rest_pred,observe_eq,empty_iff I,Good,Normal,Safe,Hard]

def engine (vs : List V) : Engine V where
  observe := observe G
  part := part G vs
  peel := peel G vs
  pick := pick G vs

theorem valid (vs : List V) (all : ∀ x, x ∈ vs) : Valid G (engine G vs) := by
  refine ⟨observe_eq G,part_spec G vs all,peel_spec G vs all,?_⟩
  intro I D
  simp only [engine,pick]
  cases eq : vs.find? (check G vs I D) with
  | some a => exact (check_eq G vs all I D a).mp (List.find?_some eq)
  | none =>
    rintro ⟨a,h⟩
    exact List.find?_eq_none.mp eq a (all a) ((check_eq G vs all I D a).mpr h)

end Scan
end PD
