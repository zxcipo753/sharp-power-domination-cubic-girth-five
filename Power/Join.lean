module
public import Power.Basic
@[expose] public section

/-!
Joining rooted graphs by one edge adds one to each root degree. A branch has a
lower bound even with its root given for free. Its upper bound uses no force
from the root, so it remains valid when a new neighbor is attached there.
-/
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

open Sum
variable {W : Type} {H : SimpleGraph W}
def link (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) : SimpleGraph (V ⊕ W) where
  Adj
    | inl x, inl y => G.Adj x y
    | inr x, inr y => H.Adj x y
    | inl x, inr y => x = a ∧ y = b
    | inr x, inl y => x = b ∧ y = a
  symm := by
    constructor
    rintro (x|x) (y|y)
    · exact Adj.symm
    · exact And.symm
    · exact And.symm
    · exact Adj.symm
  loopless := by
    constructor
    rintro (x|x)
    · exact G.irrefl
    · exact H.irrefl

theorem link_high (a : V) (b : W) (g : High G) (h : High H) : High (link G H a b) := by
  constructor
  · rintro (x|x) (y|y) (z|z)
    all_goals simp only [link]
    · exact g.1 _ _ _
    all_goals first | exact h.1 _ _ _ | grind [SimpleGraph.irrefl]
  · rintro (x|x) (y|y) (z|z) (w|w)
    all_goals simp only [link, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
    all_goals first | exact g.2 _ _ _ _ | exact h.2 _ _ _ _ | grind [SimpleGraph.irrefl]

theorem link_connected (a : V) (b : W) (g : G.Connected) (h : H.Connected) :
    (link G H a b).Connected := by
  let f : G →g link G H a b := ⟨inl, fun {_ _} e => e⟩
  let i : H →g link G H a b := ⟨inr, fun {_ _} e => e⟩
  have e : (link G H a b).Adj (inl a) (inr b) := ⟨rfl, rfl⟩
  have r : ∀ x, (link G H a b).Reachable (inl a) x := by
    rintro (x|x)
    · exact (g.preconnected a x).map f
    · exact e.reachable.trans ((h.preconnected b x).map i)
  let : Nonempty (V ⊕ W) := ⟨inl a⟩
  exact ⟨fun x y => (r x).symm.trans (r y)⟩

def Count (G : SimpleGraph V) (x : V) (d : ℕ) : Prop :=
  ∃ N : Finset V, N.card = d ∧ ∀ y, y ∈ N ↔ G.Adj x y

structure Branch (G : SimpleGraph V) (a : V) (d n : ℕ) : Prop where
  high : High G
  conn : G.Connected
  root : Count G a d
  other : ∀ x, x ≠ a → Count G x 3
  lower : ∀ S : Finset V, Covers G (fun x => x = a ∨ Sees G S x) → n ≤ S.card
  upper : ∃ S : Finset V, S.card = n ∧ ∀ O : V → Prop,
    (∀ x, x ≠ a → StableAt G O x) → (∀ x, Sees G S x → O x) → ∀ x, d ≠ 0 ∨ x ≠ a → O x

variable {a : V} {b : W} {d n m : ℕ}

theorem link_lower (l : Branch G a d n) (r : Branch H b 2 m)
    (S : Finset (V ⊕ W)) (p : Covers (link G H a b) (fun x => x = inl a ∨ Sees (link G H a b) S x)) :
    n + m ≤ S.card := by
  have left : n ≤ S.toLeft.card := by
    apply l.lower
    let A := Seen G (fun x => x = a ∨ Sees G S.toLeft x)
    let O : V ⊕ W → Prop := Sum.elim A (fun _ => True)
    have c : Closed (link G H a b) O := by
      rintro (x|x) hx (y|y) e t
      · exact Seen.force (x := x) hx e (fun z ez ne => t (inl z) ez (by simpa))
      · trivial
      · exact Seen.start (.inl e.2)
      · trivial
    have init : ∀ x, x = inl a ∨ Sees (link G H a b) S x → O x := by
      rintro (x|x) h
      · apply Seen.start
        rcases h with eq | hx | ⟨y|y, hy, e⟩
        · exact .inl (inl.inj eq)
        · exact .inr (.inl (by simpa using hx))
        · exact .inr (.inr ⟨y, by simpa using hy, e⟩)
        · exact .inl e.2
      · trivial
    exact fun x => covers_iff.mp p O c init (inl x)
  have right : m ≤ S.toRight.card := by
    apply r.lower
    let A := Seen H (fun x => x = b ∨ Sees H S.toRight x)
    let O : V ⊕ W → Prop := Sum.elim (fun _ => True) A
    have c : Closed (link G H a b) O := by
      rintro (x|x) hx (y|y) e t
      · trivial
      · exact Seen.start (.inl e.2)
      · trivial
      · exact Seen.force (x := x) hx e (fun z ez ne => t (inr z) ez (by simpa))
    have init : ∀ x, x = inl a ∨ Sees (link G H a b) S x → O x := by
      rintro (x|x) h
      · trivial
      · apply Seen.start
        rcases h with eq | hx | ⟨y|y, hy, e⟩
        · contradiction
        · exact .inr (.inl (by simpa using hx))
        · exact .inl e.2
        · exact .inr (.inr ⟨y, by simpa using hy, e⟩)
    exact fun x => covers_iff.mp p O c init (inr x)
  exact (Nat.add_le_add left right).trans_eq (by rw [← card_disjSum, toLeft_disjSum_toRight])

theorem link_branch (l : Branch G a d n) (r : Branch H b 2 m) :
    Branch (link G H a b) (inl a) (d+1) (n+m) := by
  classical
  refine ⟨link_high _ _ l.high r.high, link_connected _ _ l.conn r.conn, ?_, ?_,
    link_lower l r, ?_⟩
  · obtain ⟨N, hn, e⟩ := l.root
    refine ⟨N.disjSum {b}, by simp [hn], ?_⟩
    rintro (y|y) <;> simp [link, e]
  · rintro (x|x) ne
    · have nx : x ≠ a := by simpa using ne
      obtain ⟨N, hn, e⟩ := l.other x nx
      refine ⟨N.disjSum ∅, by simp [hn], ?_⟩
      rintro (y|y) <;> simp [link, e, nx]
    · by_cases nx : x = b
      · subst x
        obtain ⟨N, hn, e⟩ := r.root
        refine ⟨disjSum {a} N, by simp [hn], ?_⟩
        rintro (y|y) <;> simp [link, e]
      · obtain ⟨N, hn, e⟩ := r.other x nx
        refine ⟨disjSum ∅ N, by simp [hn], ?_⟩
        rintro (y|y) <;> simp [link, e, nx]
  · obtain ⟨S, sn, s⟩ := l.upper
    obtain ⟨T, tm, t⟩ := r.upper
    refine ⟨S.disjSum T, by simp [sn, tm], ?_⟩
    intro O c i
    have rt : ∀ y, O (inr y) := by
      apply fun y => t (fun z => O (inr z)) ?_ ?_ y (.inl (by decide))
      · intro x ne hx y e j
        apply c (inr x) (by simp) hx (inr y) e
        rintro (z|z) ez nz
        · exact (ne ez.1).elim
        · exact j z ez (by simpa using nz)
      · rintro x (hs | ⟨y, hy, e⟩)
        · exact i _ (.inl (by simpa))
        · exact i _ (.inr ⟨inr y, by simpa, e⟩)
    have oa : O (inl a) := by
      apply c (inr b) (by simp) (rt b) (inl a) ⟨rfl,rfl⟩
      rintro (z|z) e ne
      · exact (ne (congrArg inl e.2)).elim
      · exact rt _
    rintro (x|x) _
    · by_cases eq : x = a
      · exact eq ▸ oa
      refine s (fun z => O (inl z)) ?_ ?_ x (.inr eq)
      · intro u ne hu y e j
        apply c (inl u) (by simpa) hu (inl y) e
        rintro (z|z) ez nz
        · exact j z ez (by simpa using nz)
        · exact rt _
      · rintro u (hs | ⟨y, hy, e⟩)
        · exact i _ (.inl (by simpa))
        · exact i _ (.inr ⟨inl y, by simpa, e⟩)
    · exact rt _

theorem branch_cubic [Fintype V] (l : Branch G a 3 n) : Cubic G ∧ gamma G = n := by
  constructor
  · intro x
    by_cases h : x = a
    · subst x; exact l.root
    exact l.other x h
  apply Nat.le_antisymm
  · obtain ⟨S, hs, c⟩ := l.upper
    rw [← hs]
    exact gamma_le (S := S) (covers_iff.mpr fun O ho i x =>
      c O (fun y _ => ho y) i x (.inl (by decide)))
  · obtain ⟨S, hs, h⟩ := gamma_spec G
    rw [← hs]
    exact l.lower S (covers_iff.mpr fun O ho i =>
      covers_iff.mp h O ho fun x hx => i x (.inr hx))

end PD
