module
public import Power.Rule
@[expose] public section

/-!
A run processes all remaining vertices together. The outer solver separates
components and starts a new subproblem only after a successful peel. Credit
assigns an additive allowance to each child using its crossing incidences.
The executable engine is supplied by Scan.valid.
-/
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

open scoped Classical
variable {O T : V → Prop} {D S A B K Z P : Finset V} {a b c p : V}

structure Engine (V : Type) where
  observe : Finset V → Finset V → Finset V
  part : Finset V → Finset V → Finset V
  peel : Finset V → Finset V → Option (Finset V)
  pick : Finset V → Finset V → Option V

def pred (A : Finset V) (x : V) := x ∈ A

structure Valid [Fintype V] (G : SimpleGraph V) (e : Engine V) : Prop where
  observe : ∀ I S, pred (e.observe I S) = Advance G (pred I) S
  part : ∀ I D, Region G (pred I) D → D.Nonempty →
    e.part I D ⊆ D ∧ Component G (pred I) (e.part I D)
  peel : ∀ I D, match e.peel I D with
    | some S => Peel G (pred I) D S
    | none => ¬ Splits G (pred I) D
  pick : ∀ I D, match e.pick I D with
    | some a => Good G (pred I) D a
    | none => ¬ ∃ a, Good G (pred I) D a

structure Output (V : Type) where
  seeds : Finset V
  calls : ℕ

variable [decV : DecidableEq V]

def run (e : Engine V) : ℕ → Finset V → Finset V → Output V
  | 0, _, _ => ⟨∅,1⟩
  | n+1, I, D =>
    match e.pick I D with
    | none => ⟨∅,1⟩
    | some a =>
      let T := e.observe I {a}
      let child := run e n T (D \ T)
      ⟨{a} ∪ child.seeds,child.calls+1⟩

def solve (e : Engine V) : ℕ → Finset V → Finset V → Output V
  | 0, _, _ => ⟨∅,1⟩
  | n+1, I, D =>
    if D = ∅ then ⟨∅,1⟩ else
    let C := e.part I D
    let tail := solve e n I (D \ C)
    let block := match e.peel I C with
      | none => run e (n+1) I C
      | some S =>
        let T := e.observe I S
        let child := solve e n T (C \ T)
        ⟨S ∪ child.seeds,child.calls⟩
    ⟨block.seeds ∪ tail.seeds,1+block.calls+tail.calls⟩

variable [Fintype V] {e : Engine V} {I J L : Finset V}

omit [Fintype V] in
theorem rest_pred (D I : Finset V) : D \ I = rest D (pred I) := by
  ext; simp [pred]

theorem rest_observe (ok : Valid G e) (D I S : Finset V) :
    D \ e.observe I S = rest D (Advance G (pred I) S) := by
  rw [rest_pred,ok.observe]

variable (conn : G.Connected) (g : High G) (r : Cubic G) (ok : Valid G e)
include conn g r ok

omit conn g r ok [Fintype V] in
theorem append' (sub : S ⊆ D) (v : Solves G (Advance G O S) (rest D (Advance G O S)) P) :
    Solves G O D (S ∪ P) := by
  rw [Subsingleton.elim decV (fun a b => Classical.propDecidable (a = b))]
  exact append_seeds sub v

omit conn g r ok [Fintype V] in
theorem combine' (u : Solves G O A S) (v : Solves G O B P) : Solves G O (A ∪ B) (S ∪ P) := by
  rw [Subsingleton.elim decV (fun a b => Classical.propDecidable (a = b))]
  exact combine u v

omit conn g r ok [Fintype V] in
theorem rem' (reg : Region G O D) (h : Region G O A) : Region G O (D \ A) := by
  rw [Subsingleton.elim decV (fun a b => Classical.propDecidable (a = b))]
  exact remainder reg h

omit conn g r ok [Fintype V] in
theorem split' (G : SimpleGraph V) (O : V → Prop) (A : Finset V) (sub : B ⊆ K) :
    edges G O A K = edges G O A B + edges G O A (K \ B) := by
  rw [Subsingleton.elim decV (fun a b => Classical.propDecidable (a = b))]
  exact esplit G O A sub

theorem run_spec (si : Sound G (pred I)) (c : Component G (pred I) L)
    (skip : ¬ Splits G (pred I) L) {n : ℕ} (s : Sound G (pred J)) (reg : Region G (pred J) D)
    (dl : D ⊆ L) (fuel : D.card ≤ n) :
    let o := run e n J D
    Solves G (pred J) D o.seeds ∧ o.calls ≤ D.card+1 ∧
      ∃ A m, Pack G (pred J) D A m ∧ 6*o.seeds.card ≤ D.card + 2*(m/2) + slack (pred J) := by
  induction n generalizing J D with
  | zero =>
    have eq := card_eq_zero.mp (show D.card = 0 by omega)
    subst D
    exact ⟨⟨by simp [run],by simp⟩,by simp [run],_,_,.nil,by simp [run]⟩
  | succ n ih =>
    have chosen := ok.pick J D
    cases eq : e.pick J D with
    | none =>
      rw [eq] at chosen
      have d0 : D = ∅ := by
        by_contra ne
        exact chosen (rule_exists conn g r si c skip s reg dl (nonempty_iff_ne_empty.mpr ne))
      subst D
      exact ⟨⟨by simp [run,eq],by simp⟩,by simp [run,eq],_,_,.nil,by simp [run,eq]⟩
    | some a =>
      rw [eq] at chosen
      change Good G (pred J) D a at chosen
      have sd := singleton_subset_iff.mpr chosen.1
      have st := advance_sound r s {a}
      have rg := rest_region s reg sd
      have sz := sizes D (Advance G (pred J) {a})
      have pos := card_pos.mpr (gain_live (G := G) (O := pred J) chosen.1)
      have st' : Sound G (pred (e.observe J {a})) := by rw [ok.observe]; exact st
      have rg' : Region G (pred (e.observe J {a})) (D \ e.observe J {a}) := by
        rw [rest_observe ok,ok.observe]; exact rg
      obtain ⟨sol,calls,A,m,p,b⟩ := ih st' rg' (sdiff_subset.trans dl)
        (by rw [rest_observe ok]; omega)
      have z : slack (Advance G (pred J) {a}) = 0 := by
        have i := (from_seed G (pred J) a).1
        exact ite_eq_right (fun h => h a i)
      rw [rest_observe ok,ok.observe] at sol p
      rw [rest_observe ok] at calls b
      rw [ok.observe,z] at b
      obtain ⟨B,k,h,bd⟩ := good_pays g r s reg chosen A m p
      have un := card_union_le ({a} : Finset V) (run e n (e.observe J {a}) (D \ e.observe J {a})).seeds
      rw [card_singleton,rest_observe ok] at un
      simp only [run,eq,rest_observe ok]
      refine ⟨append' sd sol,?_,B,k,h,?_⟩ <;> omega

omit conn g r ok in
def Credit (G : SimpleGraph V) (O : V → Prop) (D : Finset V) (fee : Finset V → ℕ) :=
  ∀ A ⊆ D, ∀ B ⊆ A, Component G O B → fee (A \ B) + 2 ≤ fee A

theorem solve_spec {n : ℕ} (s : Sound G (pred J)) (reg : Region G (pred J) D)
    (fuel : D.card ≤ n) (fee : Finset V → ℕ) (credit : Credit G (pred J) D fee) :
    let o := solve e n J D
    Solves G (pred J) D o.seeds ∧ o.calls ≤ 4*D.card+1 ∧ 6*o.seeds.card ≤ D.card + fee D := by
  induction n generalizing J D fee with
  | zero =>
    have eq := card_eq_zero.mp (show D.card = 0 by omega)
    subst D
    simp [solve,Solves]
  | succ n ih =>
    rcases D.eq_empty_or_nonempty with d0|live
    · subst D; simp [solve,Solves]
    let C := e.part J D
    obtain ⟨cd,cc⟩ := ok.part J D reg live
    change C ⊆ D at cd
    change Component G (pred J) C at cc
    have p : 0 < C.card := card_pos.mpr cc.live
    have size : (D \ C).card + C.card = D.card := card_sdiff_add_card_eq_card cd
    have tail : Credit G (pred J) (D \ C) fee :=
      fun A m => credit A (m.trans sdiff_subset)
    obtain ⟨ts,tc,tb⟩ := ih s (rem' reg cc.toRegion) (by omega) fee tail
    have pay : fee (D \ C) + 2 ≤ fee D := credit D (Subset.refl _) C cd cc
    let block := match e.peel J C with
      | none => run e (n+1) J C
      | some S =>
        let T := e.observe J S
        let child := solve e n T (C \ T)
        (⟨S ∪ child.seeds,child.calls⟩ : Output V)
    have main : Solves G (pred J) C block.seeds ∧ block.calls + 1 ≤ 4*C.card ∧
        6*block.seeds.card ≤ C.card + 2 := by
      have pe := ok.peel J C
      unfold block
      cases eq : e.peel J C with
      | none =>
        rw [eq] at pe
        dsimp only
        obtain ⟨sol,calls,A,m,pack,b⟩ := run_spec conn g r ok s cc pe (n := n+1) s cc.toRegion
          (Subset.refl C) (by omega)
        have z := no_debt g r s cc pe pack
        have sl : slack (pred J) ≤ 2 := by unfold slack; split <;> omega
        change (run e (n+1) J C).calls ≤ C.card + 1 at calls
        change 6*(run e (n+1) J C).seeds.card ≤ C.card + 2*(m/2) + slack (pred J) at b
        exact ⟨sol,by omega,by omega⟩
      | some S =>
        rw [eq] at pe
        dsimp only
        obtain ⟨sc,_,kl,b⟩ := pe
        let T := Advance G (pred J) S
        let K := gain C T
        have pk : 0 < K.card := card_pos.mpr kl
        have sz : K.card + (rest C T).card = C.card := sizes C T
        have st := advance_sound r s S
        have rg := rest_region s cc.toRegion sc
        have childCredit : Credit G T (rest C T) (edges G (pred J) K) := by
          intro A ar B ba cb
          have two : 2 ≤ edges G (pred J) K B :=
            component_cut r s cc st (old _) kl cb (ba.trans ar)
          rw [split' G (pred J) K ba]
          omega
        have so : Sound G (pred (e.observe J S)) := by rw [ok.observe]; exact st
        have ro : Region G (pred (e.observe J S)) (rest C T) := by rw [ok.observe]; exact rg
        have co : Credit G (pred (e.observe J S)) (rest C T) (edges G (pred J) K) := by
          rw [ok.observe]; exact childCredit
        obtain ⟨sol,calls,bound⟩ := ih so ro (by omega) _ co
        rw [ok.observe] at sol
        have un := card_union_le S (solve e n (e.observe J S) (rest C T)).seeds
        change 6*S.card + edges G (pred J) K (rest C T) ≤ K.card + 2 at b
        rw [show C \ e.observe J S = rest C T from rest_observe ok _ _ _]
        exact ⟨append' sc sol,by omega,by omega⟩
    let tailOut := solve e n J (D \ C)
    have un := card_union_le block.seeds tailOut.seeds
    have joined := combine' main.1 ts
    rw [union_sdiff_of_subset cd] at joined
    rw [solve,ite_eq_right (nonempty_iff_ne_empty.mp live)]
    change Solves G (pred J) D (block.seeds ∪ tailOut.seeds) ∧
      1+block.calls+tailOut.calls ≤ 4*D.card+1 ∧
      6*(block.seeds ∪ tailOut.seeds).card ≤ D.card + fee D
    change tailOut.calls ≤ 4*(D \ C).card+1 at tc
    change 6*tailOut.seeds.card ≤ (D \ C).card+fee (D \ C) at tb
    exact ⟨joined,by omega,by omega⟩

theorem relative_run (s : Sound G (pred I)) (c : Component G (pred I) D) :
    let o := solve e D.card I D
    Solves G (pred I) D o.seeds ∧ o.calls ≤ 4*D.card+1 ∧ 6*o.seeds.card ≤ D.card+2 := by
  let fee : Finset V → ℕ := fun A => if A = ∅ then 0 else 2
  have credit : Credit G (pred I) D fee := by
    intro A ad B ba cb
    have db := c.minimal B (ba.trans ad) cb.live cb.toRegion
    have eq := Subset.antisymm ba (ad.trans db)
    subst B
    simp [fee,nonempty_iff_ne_empty.mp cb.live]
  simpa only [fee,ite_eq_right (nonempty_iff_ne_empty.mp c.live)] using
    solve_spec conn g r ok s c.toRegion (le_refl _) fee credit

end PD
