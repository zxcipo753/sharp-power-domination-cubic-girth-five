module
public import Power.Exit
@[expose] public section

/-!
A Pack records a disjoint family by its support and total weight. We transport
an arbitrary family backwards through a step. This avoids forming a maximum and
keeps the packing out of the executable selection rule.
-/
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

open scoped Classical
variable {O T : V → Prop} {D S A B K Z P : Finset V} {a b c p : V}

variable [Fintype V] {F : Finset V} {n : ℕ}

noncomputable def hood (G : SimpleGraph V) (F : Finset V) := univ.filter (Sees G F)

@[simp] theorem in_hood : a ∈ hood G F ↔ Sees G F a := by simp [hood]

theorem hood_sub (reg : Region G O D) (sub : F ⊆ D) :
    rest (hood G F) O ⊆ D := by
  intro x hx
  obtain ⟨m,nx⟩ := in_rest.mp hx
  rcases in_hood.mp m with h|⟨y,hy,e⟩
  · exact sub h
  exact reg.stay _ (sub hy) _ (black (reg.free _ (sub hy)) nx e)

theorem label_split (free : ∀ x ∈ F, ¬ O x) :
    rest (hood G F) O = F ∪ missing G F O := by
  ext x
  simp only [in_rest,in_hood,Sees,mem_union,missing,mem_filter,mem_univ,true_and]
  by_cases hx : x ∈ F
  · simp [hx,free _ hx]
  simp [hx]

theorem label_size (G : SimpleGraph V) (free : ∀ x ∈ F, ¬ O x) :
    (rest (hood G F) O).card = F.card + (missing G F O).card := by
  rw [label_split free, card_union_of_disjoint]
  exact disjoint_left.mpr fun x hx h => (mem_filter.mp h).2.1 hx

theorem hood_old (reg : Region G O D) (sub : F ⊆ D) :
    D ∩ hood G F = rest (hood G F) O := by
  ext x
  exact ⟨fun h => in_rest.mpr ⟨(mem_inter.mp h).2,reg.free _ (mem_inter.mp h).1⟩,
    fun h => mem_inter.mpr ⟨hood_sub reg sub h,(in_rest.mp h).1⟩⟩

theorem port_count (reg : Region G O D) (le : ∀ x, O x → T x) (sub : F ⊆ rest D T) :
    (missing G F O).card = (missing G F T).card + (gain D T ∩ hood G F).card := by
  have fd : F ⊆ D := fun _ h => (in_rest.mp (sub h)).1
  have eq : missing G F O = missing G F T ∪ (gain D T ∩ hood G F) := by
    ext x
    simp only [mem_union,mem_inter,in_gain,in_hood,missing,mem_filter,mem_univ,true_and,Sees]
    constructor
    · rintro ⟨n,e,o⟩
      by_cases t : T x
      · have dx := hood_sub reg fd (in_rest.mpr ⟨in_hood.mpr (.inr e),o⟩)
        exact .inr ⟨⟨dx,t⟩,.inr e⟩
      exact .inl ⟨n,e,t⟩
    rintro (⟨n,e,t⟩|⟨⟨dx,tx⟩,h⟩)
    · exact ⟨n,e,fun o => t (le _ o)⟩
    have n : x ∉ F := fun m => (in_rest.mp (sub m)).2 tx
    exact ⟨n,h.resolve_left n,reg.free _ dx⟩
  rw [eq,card_union_of_disjoint]
  exact disjoint_left.mpr fun x h m => (mem_filter.mp h).2.2.2 (in_gain.mp (mem_inter.mp m).1).2

theorem no_overlap (sub : F ⊆ rest D T) (i : Interior G T a) : a ∉ hood G F := by
  intro h
  rcases in_hood.mp h with l|⟨y,hy,e⟩
  · exact (in_rest.mp (sub l)).2 i.1
  exact (in_rest.mp (sub hy)).2 (i.2 y e.symm)

inductive Pack (G : SimpleGraph V) (O : V → Prop) (D : Finset V) : Finset V → ℕ → Prop
  | nil : Pack G O D ∅ 0
  | add {F A : Finset V} {n : ℕ} (f : Fort G F) (k : F.card = 4) (sub : F ⊆ D)
      (dis : Disjoint (hood G F) A) (tail : Pack G O D A n) :
      Pack G O D (hood G F ∪ A) ((2 - (missing G F O).card) + n)

theorem Pack.avoid (h : Pack G T (rest D T) A n) (i : Interior G T a) : a ∉ A := by
  induction h with
  | nil => simp
  | add _ _ sub _ _ ih => exact fun m => (mem_union.mp m).elim (no_overlap sub i) ih

omit [Fintype V] in
theorem cap_add (K : Finset V) (h : Disjoint A B) :
    (K ∩ (A ∪ B)).card = (K ∩ A).card + (K ∩ B).card := by
  rw [inter_union_distrib_left,card_union_of_disjoint (h.mono inter_subset_right inter_subset_right)]

theorem shift (reg : Region G O D) (le : ∀ x, O x → T x) (h : Pack G T (rest D T) A n) :
    ∃ m, Pack G O D A m ∧ n ≤ m + (gain D T ∩ A).card := by
  induction h with
  | nil => exact ⟨0,.nil,by simp⟩
  | add f k sub dis _ ih =>
    obtain ⟨m,tail,b⟩ := ih
    refine ⟨_,.add f k (fun _ e => (in_rest.mp (sub e)).1) dis tail, ?_⟩
    rw [cap_add _ dis,port_count reg le sub]
    omega

def Hard (G : SimpleGraph V) (O : V → Prop) (D : Finset V) :=
  ∀ F ⊆ D, Fort G F → F.card = 4 → 4 ≤ (missing G F O).card

def Safe (G : SimpleGraph V) (T : V → Prop) (D : Finset V) :=
  ∀ F ⊆ rest D T, Fort G F → F.card = 4 → (missing G F T).card ≠ 0

theorem ordinary_charge (reg : Region G O D) (le : ∀ x, O x → T x)
    (hard : Hard G O D) (h : Pack G T (rest D T) A n) :
    2*n ≤ (gain D T ∩ A).card ∧ (Safe G T D → 3*n ≤ (gain D T ∩ A).card) := by
  induction h with
  | nil => simp
  | @add F B m f k sub dis _ ih =>
    have b := hard F (fun _ e => (in_rest.mp (sub e)).1) f k
    rw [port_count reg le sub] at b
    rw [cap_add _ dis]
    constructor
    · omega
    intro safe
    have := safe F sub f k
    have := ih.2 safe
    omega

theorem empty_cost (h : Pack G O D A n)
    (clean : ∀ F ⊆ D, Fort G F → F.card = 4 → 2 ≤ (missing G F O).card) : n = 0 := by
  induction h with
  | nil => rfl
  | add f k sub _ _ ih => have := clean _ sub f k; omega

def Pays (G : SimpleGraph V) (O : V → Prop) (D : Finset V) (a : V) (allowance : ℕ) :=
  let T := Advance G O {a}
  ∀ A n, Pack G T (rest D T) A n →
    ∃ B m, Pack G O D B m ∧ 6 + 2*(n/2) ≤ (gain D T).card + 2*(m/2) + allowance

omit [Fintype V] in
theorem even_gain (g : High G) (r : Cubic G) (s : Sound G O) (reg : Region G O D)
    (sub : S ⊆ D) : (gain D (Advance G O S)).card % 2 = 0 := by
  have := even_region g r s reg
  have := even_region g r (advance_sound r s S) (rest_region s reg sub)
  have := sizes D (Advance G O S)
  omega

omit [Fintype V] in
theorem move_eq (G : SimpleGraph V) (O : V → Prop) (a : V) : Move G O a = Advance G O {a} := by
  unfold Move Advance
  simp [Sees]

theorem finish_pays (g : High G) (r : Cubic G) (s : Sound G O) (reg : Region G O D)
    (f : Fort G F) (k : F.card = 4) (sub : F ⊆ D) (ha : a ∈ D)
    (done : ∀ p, Sees G F p → Interior G (Advance G O {a}) p) (b : ℕ) :
    Pays G O D a b := by
  intro A n pack
  obtain ⟨m,prior,ineq⟩ := shift reg (old {a}) pack
  have dis : Disjoint (hood G F) A :=
    disjoint_left.mpr fun x hx => pack.avoid (done x (in_hood.mp hx))
  refine ⟨_,_,.add f k sub dis prior,?_⟩
  let T := Advance G O {a}
  have small : rest (hood G F) O ⊆ gain D T ∩ hood G F := by
    intro x hx
    have m := (in_rest.mp hx).1
    exact mem_inter.mpr ⟨in_gain.mpr ⟨hood_sub reg sub hx,(done _ (in_hood.mp m)).1⟩,m⟩
  have cnt := card_le_card small
  rw [label_size (O := O) G (fun x hx => reg.free _ (sub hx)),k] at cnt
  have total := card_le_card (inter_subset_left (s₁ := gain D T) (s₂ := hood G F ∪ A))
  rw [cap_add _ dis] at total
  have even := even_gain g r s reg (singleton_subset_iff.mpr ha)
  unfold T at *
  have aux : 6+n ≤ (gain D (Advance G O {a})).card + (2 - (missing G F O).card + m) := by omega
  generalize 2 - (missing G F O).card + m = z at aux ⊢
  omega

end PD
