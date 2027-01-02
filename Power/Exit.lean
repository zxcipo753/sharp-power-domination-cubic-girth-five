module
public import Power.Edges
@[expose] public section

/-!
Grow the gained set from P. Every added vertex supplies an edge to an earlier
vertex. Each remaining component costs two crossing incidences. These estimates
combine directly, without choosing a spanning tree or indexing the components.
-/
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

open scoped Classical
variable {O T : V → Prop} {D S A B K Z P : Finset V} {a b c p : V}

theorem trace_edge (s : Sound G O) (reg : Region G O D) (sub : S ⊆ D)
    (inA : S ⊆ A) (miss : ¬ gain D (Advance G O S) ⊆ A) :
    ∃ x ∈ gain D (Advance G O S) \ A, ∃ y ∈ A, R G O x y := by
  by_contra none
  apply miss
  intro x hx
  have nx := reg.free x (in_gain.mp hx).1
  have tx := (in_gain.mp hx).2
  clear hx
  have step : ∀ x, Advance G O S x → ¬ O x → ∀ y ∈ A, R G O x y → x ∈ A := by
    intro a ta na b hb e
    by_contra u
    exact none ⟨a,mem_sdiff.mpr ⟨in_gain.mpr ⟨backtrace s sub reg ta na,ta⟩,u⟩,b,hb,e⟩
  induction tx with
  | start h =>
    rcases h with o|t|⟨y,ty,e⟩
    · contradiction
    · exact inA t
    · exact step _ (.start (.inr (.inr ⟨y,ty,e⟩))) nx y (inA ty) (black nx (reg.free _ (sub ty)) e.symm)
  | @force p a tp e h ih js =>
    have run := step _ (.force tp e h) nx
    by_cases op : O p
    · obtain ⟨b,bp,ne,nb⟩ := other s.1 op e.symm nx
      exact run b (js b bp.symm ne nb) ⟨nx,nb,ne.symm,.inr ⟨p,op,e.symm,bp⟩⟩
    exact run p (ih op) (black nx op e.symm)

theorem many_edges (s : Sound G O) (reg : Region G O D) (sub : S ⊆ D)
    (inP : S ⊆ P) (inK : P ⊆ K) (eq : K = gain D (Advance G O S)) :
    2 * (K \ P).card ≤ edges G O (K \ P) (K \ P) + 2 * edges G O (K \ P) P := by
  suffices grow : ∀ n : ℕ, ∀ A : Finset V, P ⊆ A → A ⊆ K → (A \ P).card = n →
      2*n ≤ edges G O (A \ P) (A \ P) + 2*edges G O (A \ P) P →
      ∀ m, n + m = (K \ P).card →
        2 * (K \ P).card ≤ edges G O (K \ P) (K \ P) + 2 * edges G O (K \ P) P by
    exact grow 0 P (Subset.refl _) inK (by simp) (by simp) (K \ P).card (by simp)
  intro n A pa ak an bound m
  induction m generalizing n A with
  | zero =>
    intro h
    have := card_sdiff_add_card_eq_card pa
    have := card_sdiff_add_card_eq_card inK
    have ae := eq_of_subset_of_card_le ak (by omega)
    subst A; rwa [an]
  | succ m ih =>
    intro h
    have miss : ¬ K ⊆ A := by
      intro sub'
      have ae := Subset.antisymm ak sub'
      subst A
      omega
    obtain ⟨x,hx,y,hy,e⟩ := trace_edge s reg sub (inP.trans pa) (eq ▸ miss)
    rw [← eq] at hx
    obtain ⟨kx,nx⟩ := mem_sdiff.mp hx
    have np : x ∉ P := fun u => nx (pa u)
    have nz : x ∉ A \ P := fun u => nx (mem_sdiff.mp u).1
    have split : insert x A \ P = insert x (A \ P) := by
      ext j; simp; grind
    apply ih (n+1) (insert x A) (pa.trans (subset_insert _ _)) (insert_subset kx ak)
    · rw [split,card_insert_of_notMem nz,an]
    · have d : Disjoint {x} (A \ P) := by simp [nx]
      have ex := edge_one (mem_singleton_self x) hy e
      rw [esplit G O _ pa] at ex
      rw [split,← singleton_union, eadd _ _ _ d,rev, rev G O _ (A \ P), rev G O _ P,
        eadd _ _ _ d,eadd _ _ _ d,eadd _ _ _ d,rev G O (A \ P) {x}, rev G O P {x},
        rev G O P (A \ P)]
      omega
    · omega

theorem component_cut (g : Cubic G) (s : Sound G O) (h : Component G O D)
    (t : Sound G T) (le : ∀ x, O x → T x) (live : (gain D T).Nonempty)
    (ca : Component G T A) (sub : A ⊆ rest D T) :
    2 ≤ edges G O (gain D T) A := by
  have ad : A ⊆ D := fun _ m => (in_rest.mp (sub m)).1
  have miss : ¬ D ⊆ A := by
    obtain ⟨x,hx⟩ := live
    obtain ⟨dx,tx⟩ := in_gain.mp hx
    exact fun u => ca.free x (u dx) tx
  obtain ⟨a,ha,b,db,nb,e⟩ := cut h ad ca.live miss
  have na := ca.free a ha
  have tb : T b := by
    by_contra nt
    rcases e.2.2.2 with ab|⟨p,op,ap,bp⟩
    · exact nb (ca.stay _ ha _ (black na nt ab))
    exact nb (ca.stay _ ha _ ⟨na,nt,e.2.2.1,.inr ⟨p,le p op,ap,bp⟩⟩)
  have ab := (cross g s t.1 le tb na e.rev).symm
  obtain ⟨c,cb,ne,nc⟩ := other t.1 tb ab na
  have ac : R G T a c := ⟨na,nc,ne.symm,.inr ⟨b,tb,ab,cb⟩⟩
  exact edge_two (in_gain.mpr ⟨db,tb⟩) ha (ca.stay a ha _ ac) ne.symm e.rev
    (black e.2.1 (fun oc => nc (le _ oc)) cb.symm)

theorem combine (u : Solves G O A S) (v : Solves G O B P) : Solves G O (A ∪ B) (S ∪ P) := by
  have mono : ∀ X ⊆ S ∪ P, ∀ a, Advance G O X a → Advance G O (S ∪ P) a := by
    intro X sub a
    apply seen_le (seen_closed _ _)
    rintro y (oy|sy|⟨x,hx,e⟩)
    · exact old _ _ oy
    · exact .start (.inr (.inl (sub sy)))
    · exact .start (.inr (.inr ⟨x,sub hx,e⟩))
  refine ⟨union_subset_union u.1 v.1,?_⟩
  intro x hx
  rcases mem_union.mp hx with l|r
  · exact mono S subset_union_left _ (u.2 x l)
  exact mono P subset_union_right _ (v.2 x r)

theorem pay_children (r : Cubic G) (s : Sound G O) (h : Component G O D)
    (t : Sound G T) (le : ∀ x, O x → T x) (live : (gain D T).Nonempty)
    (ih : ∀ A, Component G T A → A.card < D.card → Bound G T A)
    (sub : B ⊆ rest D T) (reg : Region G T B) :
    ∃ U, Solves G T B U ∧ 6*U.card ≤ B.card + edges G O (gain D T) B := by
  induction B using Finset.strongInductionOn with
  | _ B rec =>
    rcases B.eq_empty_or_nonempty with eq|bl
    · subst B; exact ⟨∅,⟨by simp,by simp⟩,by simp⟩
    obtain ⟨A,ab,ca⟩ := get_component reg bl
    have ar := ab.trans sub
    have cut2 := component_cut r s h t le live ca ar
    have sz := sizes D T
    have pos := card_pos.mpr live
    obtain ⟨U,hu,bu⟩ := ih A ca (lt_of_le_of_lt (card_le_card ar) (by omega))
    have ss : B \ A ⊂ B := by
      refine ⟨sdiff_subset,?_⟩
      obtain ⟨x,hx⟩ := ca.live
      exact fun u => (mem_sdiff.mp (u (ab hx))).2 hx
    obtain ⟨W,hw,bw⟩ := rec (B \ A) ss (sdiff_subset.trans sub) (remainder reg ca.toRegion)
    have sol := combine hu hw
    rw [union_sdiff_of_subset ab] at sol
    refine ⟨_,sol,?_⟩
    rw [esplit G O _ ab]
    have := card_union_le U W
    have := card_sdiff_add_card_eq_card ab
    omega

theorem append_seeds (sub : S ⊆ D) (v : Solves G (Advance G O S) (rest D (Advance G O S)) P) :
    Solves G O D (S ∪ P) := by
  have l : ∀ x, Advance G O S x → Advance G O (S ∪ P) x := by
    intro x
    apply seen_le (seen_closed _ _)
    rintro y (o|m|⟨z,h,e⟩)
    · exact old _ y o
    · exact .start (.inr (.inl (mem_union_left _ m)))
    · exact .start (.inr (.inr ⟨z,mem_union_left _ h,e⟩))
  refine ⟨union_subset sub (fun _ hx => (in_rest.mp (v.1 hx)).1),?_⟩
  intro x hx
  by_cases tx : Advance G O S x
  · exact l x tx
  refine seen_le (seen_closed _ _) ?_ (v.2 x (in_rest.mpr ⟨hx,tx⟩))
  rintro y (o|m|⟨z,h,e⟩)
  · exact l _ o
  · exact .start (.inr (.inl (mem_union_right _ m)))
  · exact .start (.inr (.inr ⟨z,mem_union_right _ h,e⟩))

def Peel (G : SimpleGraph V) (O : V → Prop) (D S : Finset V) : Prop :=
  let T := Advance G O S
  S ⊆ D ∧ S.card ≤ 2 ∧ (gain D T).Nonempty ∧
    6*S.card + edges G O (gain D T) (rest D T) ≤ (gain D T).card + 2

def Splits (G : SimpleGraph V) (O : V → Prop) (D : Finset V) := ∃ S, Peel G O D S

theorem whole (live : D.Nonempty)
    (sol : Solves G O D S) (small : S.card ≤ 2)
    (cost : 6*S.card ≤ D.card+2) : Splits G O D := by
  have eq : gain D (Advance G O S) = D := by
    ext; rw [in_gain]; exact ⟨And.left,fun h => ⟨h,sol.2 _ h⟩⟩
  refine ⟨S,sol.1,small,eq.symm ▸ live,?_⟩
  simpa [rest_eq,eq,edges] using cost

theorem split_exit (g : High G) (r : Cubic G) (s : Sound G O) (h : Component G O D)
    (small : S.card ≤ 2)
    (pd : P ⊆ D) (sol : Solves G O P S) (cost : 6*S.card ≤ P.card+1)
    (live : P.Nonempty) (exit : edges G O P (D \ P) ≤ 1) : Peel G O D S := by
  let T := Advance G O S
  let K := gain D T
  have pk : P ⊆ K := fun x hx => in_gain.mpr ⟨pd hx,sol.2 x hx⟩
  have kd : K ⊆ D := fun _ m => (in_gain.mp m).1
  have sd := sol.1.trans pd
  refine ⟨sd,small,live.mono pk,?_⟩
  change 6*S.card + edges G O K (rest D T) ≤ K.card + 2
  have tree := many_edges s h.toRegion sd sol.1 pk (K := K) rfl
  have deg := edge_degree g r s h.toRegion (sdiff_subset.trans kd : K \ P ⊆ D)
  rw [esplit G O _ kd,esplit G O _ pk] at deg
  have eq : K \ P ⊆ D \ P := sdiff_subset_sdiff kd (Subset.refl _)
  rw [esplit G O _ eq,rev G O P (K \ P)] at exit
  have diff_eq : (D \ P) \ (K \ P) = D \ K := by
    ext x; simp; grind
  rw [diff_eq] at exit
  rw [rest_eq]
  change 6*S.card + edges G O K (D \ K) ≤ K.card + 2
  rw [esplit' G O _ pk]
  have := card_sdiff_add_card_eq_card pk
  omega

theorem single_exit (g : High G) (r : Cubic G) (s : Sound G O) (h : Component G O D)
    (ih : ∀ T : V → Prop, Sound G T → ∀ A, Component G T A → A.card < D.card → Bound G T A)
    (pd : P ⊆ D) (sol : Solves G O P S) (cost : 6*S.card ≤ P.card+1)
    (live : P.Nonempty) (exit : edges G O P (D \ P) ≤ 1)
    (small : S.card ≤ 2) : Bound G O D := by
  obtain ⟨sd,_,kl,b⟩ := split_exit g r s h small pd sol cost live exit
  have t := advance_sound r s S
  obtain ⟨U,hu,bu⟩ := pay_children r s h t (old S) kl (ih _ t)
    (Subset.refl _) (rest_region s h.toRegion sd)
  refine ⟨_,append_seeds sd hu,?_⟩
  have := sizes D (Advance G O S)
  have := card_union_le S U
  omega

end PD
