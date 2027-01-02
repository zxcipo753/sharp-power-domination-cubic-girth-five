module
public import Power.Basic
@[expose] public section

/-!
Index u,v,w,x,y,z by ab,ac,ad,bc,bd,cd respectively. D marks a direct pair
and B marks a port observed before the move. In a closed extension the flag
for a direct pair is the conjunction of its endpoints. For any other pair
it records observation of the port. Star is the last-neighbor rule at a label.

The disjuncts of patterns are sufficient sets of flags for the seed choices in
strategy, in the same order. Direct edges lie in one of the three pairs of
opposite edges of K₄. For each matching we check the six port flags separately.
The individual implication proofs use only Status, Star and the seed observations.
-/
namespace PD
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

def Star (a u v w : Prop) : Prop :=
  (a → u → v → w) ∧ (a → u → w → v) ∧ (a → v → w → u)

def Status (D B a b u : Prop) : Prop :=
  (D → (u ↔ a ∧ b)) ∧ (B → u ∧ (a ↔ b))

def Success (Du Dv Dw Dx Dy Dz Bu Bv Bw Bx By Bz : Prop)
    (init : Prop → Prop → Prop → Prop → Prop → Prop → Prop → Prop → Prop → Prop → Prop) : Prop :=
  ∀ a b c d u v w x y z : Prop,
  Status Du Bu a b u →
  Status Dv Bv a c v →
  Status Dw Bw a d w →
  Status Dx Bx b c x →
  Status Dy By b d y →
  Status Dz Bz c d z →
  Star a u v w → Star b u x y → Star c v x z → Star d w y z →
  init a b c d u v w x y z → a ∧ b ∧ c ∧ d ∧ u ∧ v ∧ w ∧ x ∧ y ∧ z

def ata (a _b _c _d u v w _x _y _z : Prop) : Prop := a ∧ u ∧ v ∧ w
def atb (_a b _c _d u _v _w x y _z : Prop) : Prop := b ∧ u ∧ x ∧ y
def atc (_a _b c _d _u v _w x _y z : Prop) : Prop := c ∧ v ∧ x ∧ z
def atd (_a _b _c d _u _v w _x y z : Prop) : Prop := d ∧ w ∧ y ∧ z
def atu (a b _c _d u _v _w _x _y _z : Prop) : Prop := u ∧ a ∧ b
def atv (a _b c _d _u v _w _x _y _z : Prop) : Prop := v ∧ a ∧ c
def atw (a _b _c d _u _v w _x _y _z : Prop) : Prop := w ∧ a ∧ d
def atx (_a b c _d _u _v _w x _y _z : Prop) : Prop := x ∧ b ∧ c
def aty (_a b _c d _u _v _w _x y _z : Prop) : Prop := y ∧ b ∧ d
def atz (_a _b c d _u _v _w _x _y z : Prop) : Prop := z ∧ c ∧ d

open scoped Classical
set_option synthInstance.maxSize 16384 in

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem patterns (Du Dv Dw Dx Dy Dz Bu Bv Bw Bx By Bz : Prop)
    (muv : ¬ (Du ∧ Dv))
    (muw : ¬ (Du ∧ Dw))
    (mux : ¬ (Du ∧ Dx))
    (muy : ¬ (Du ∧ Dy))
    (mvw : ¬ (Dv ∧ Dw))
    (mvx : ¬ (Dv ∧ Dx))
    (mvz : ¬ (Dv ∧ Dz))
    (mwy : ¬ (Dw ∧ Dy))
    (mwz : ¬ (Dw ∧ Dz))
    (mxy : ¬ (Dx ∧ Dy))
    (mxz : ¬ (Dx ∧ Dz))
    (myz : ¬ (Dy ∧ Dz))
    (eu : ¬ (Du ∧ Bu))
    (ev : ¬ (Dv ∧ Bv))
    (ew : ¬ (Dw ∧ Bw))
    (ex : ¬ (Dx ∧ Bx))
    (ey : ¬ (Dy ∧ By))
    (ez : ¬ (Dz ∧ Bz))
    (limit : ((if Du ∨ Bu then 0 else 1) + (if Dv ∨ Bv then 0 else 1) + (if Dw ∨ Bw then 0 else 1) + (if Dx ∨ Bx then 0 else 1) + (if Dy ∨ By then 0 else 1) + (if Dz ∨ Bz then 0 else 1) : ℕ) ≤
      if Du ∨ Dv ∨ Dw ∨ Dx ∨ Dy ∨ Dz then 3 else 4) :
(Bu ∧ Bv ∧ ¬ Dy ∧ ¬ By) ∨
      (Bw ∧ Bx ∧ ¬ Du ∧ ¬ Bu) ∨
      (Bu ∧ By ∧ ¬ Dv ∧ ¬ Bv) ∨
      (Bv ∧ By ∧ ¬ Dw ∧ ¬ Bw) ∨
      (Bw ∧ Bz ∧ ¬ Dx ∧ ¬ Bx) ∨
      (Bx ∧ Bz ∧ ¬ Dw ∧ ¬ Bw) ∨
      (Bv ∧ Bw ∧ By) ∨
      (Bu ∧ Bx ∧ ¬ Dz ∧ ¬ Bz) ∨
      (Dw ∧ Bv ∧ By) ∨
      (Bw ∧ Bx ∧ ¬ Dv ∧ ¬ Bv) ∨
      (Bv ∧ Bx ∧ ¬ Dy ∧ ¬ By) ∨
      (Bu ∧ Bz ∧ ¬ Dy ∧ ¬ By) ∨
      (By ∧ Bz ∧ ¬ Dv ∧ ¬ Bv) ∨
      (Bu ∧ Bw ∧ ¬ Dz ∧ ¬ Bz) ∨
      (Bv ∧ Bw ∧ ¬ Dy ∧ ¬ By) ∨
      (Bv ∧ Bz ∧ ¬ Dy ∧ ¬ By) ∨
      (Bw ∧ By ∧ ¬ Dx ∧ ¬ Bx) ∨
      (Bx ∧ By ∧ ¬ Dv ∧ ¬ Bv) ∨
      (Dy ∧ Bu ∧ Bz) ∨
      (Dv ∧ Bu ∧ By) ∨
      (Dv ∧ By ∧ Bz) ∨
      (Dv ∧ Bx ∧ By) ∨
      (Dv ∧ Dy ∧ Bu) ∨
      (Dy ∧ Bu ∧ Bv) ∨
      (Dv ∧ Dy ∧ Bz) ∨
      (Dy ∧ Bv ∧ Bz) ∨
      (Dv ∧ Dy ∧ Bw) ∨
      (Dy ∧ Bv ∧ Bw) ∨
      (Dv ∧ Dy ∧ Bx) ∨
      (Dy ∧ Bv ∧ Bx) ∨
      (Du ∧ Dz ∧ By) ∨
      (Du ∧ Dz ∧ Bx) ∨
      (Bw ∧ By ∧ ¬ Dv ∧ ¬ Bv) ∨
      (Du ∧ Dz ∧ Bw) ∨
      (Dw ∧ Dx ∧ Bz) ∨
      (Dw ∧ Dx ∧ Bv) ∨
      (Dx ∧ Bw ∧ Bz) ∨
      (Du ∧ Dz ∧ Bv) ∨
      (Bu ∧ Bw ∧ ¬ Dx ∧ ¬ Bx) ∨
      (Dw ∧ Bx ∧ Bz) ∨
      (Dw ∧ Dx ∧ By) ∨
      (Dw ∧ Dx ∧ Bu) ∨
      (Dz ∧ Bu ∧ Bx) := by
  have check : ∀ Du Dv Dw Dx Dy Dz Bu Bv Bw Bx By Bz : Bool,
    ¬ ((Du = true) ∧ (Dv = true)) →
    ¬ ((Du = true) ∧ (Dw = true)) →
    ¬ ((Du = true) ∧ (Dx = true)) →
    ¬ ((Du = true) ∧ (Dy = true)) →
    ¬ ((Dv = true) ∧ (Dw = true)) →
    ¬ ((Dv = true) ∧ (Dx = true)) →
    ¬ ((Dv = true) ∧ (Dz = true)) →
    ¬ ((Dw = true) ∧ (Dy = true)) →
    ¬ ((Dw = true) ∧ (Dz = true)) →
    ¬ ((Dx = true) ∧ (Dy = true)) →
    ¬ ((Dx = true) ∧ (Dz = true)) →
    ¬ ((Dy = true) ∧ (Dz = true)) →
    ¬ ((Du = true) ∧ (Bu = true)) →
    ¬ ((Dv = true) ∧ (Bv = true)) →
    ¬ ((Dw = true) ∧ (Bw = true)) →
    ¬ ((Dx = true) ∧ (Bx = true)) →
    ¬ ((Dy = true) ∧ (By = true)) →
    ¬ ((Dz = true) ∧ (Bz = true)) →
    (((if (Du = true) ∨ (Bu = true) then 0 else 1) + (if (Dv = true) ∨ (Bv = true) then 0 else 1) + (if (Dw = true) ∨ (Bw = true) then 0 else 1) + (if (Dx = true) ∨ (Bx = true) then 0 else 1) + (if (Dy = true) ∨ (By = true) then 0 else 1) + (if (Dz = true) ∨ (Bz = true) then 0 else 1) : ℕ) ≤
      if (Du = true) ∨ (Dv = true) ∨ (Dw = true) ∨ (Dx = true) ∨ (Dy = true) ∨ (Dz = true) then 3 else 4) →
((Bu = true) ∧ (Bv = true) ∧ ¬ (Dy = true) ∧ ¬ (By = true)) ∨
      ((Bw = true) ∧ (Bx = true) ∧ ¬ (Du = true) ∧ ¬ (Bu = true)) ∨
      ((Bu = true) ∧ (By = true) ∧ ¬ (Dv = true) ∧ ¬ (Bv = true)) ∨
      ((Bv = true) ∧ (By = true) ∧ ¬ (Dw = true) ∧ ¬ (Bw = true)) ∨
      ((Bw = true) ∧ (Bz = true) ∧ ¬ (Dx = true) ∧ ¬ (Bx = true)) ∨
      ((Bx = true) ∧ (Bz = true) ∧ ¬ (Dw = true) ∧ ¬ (Bw = true)) ∨
      ((Bv = true) ∧ (Bw = true) ∧ (By = true)) ∨
      ((Bu = true) ∧ (Bx = true) ∧ ¬ (Dz = true) ∧ ¬ (Bz = true)) ∨
      ((Dw = true) ∧ (Bv = true) ∧ (By = true)) ∨
      ((Bw = true) ∧ (Bx = true) ∧ ¬ (Dv = true) ∧ ¬ (Bv = true)) ∨
      ((Bv = true) ∧ (Bx = true) ∧ ¬ (Dy = true) ∧ ¬ (By = true)) ∨
      ((Bu = true) ∧ (Bz = true) ∧ ¬ (Dy = true) ∧ ¬ (By = true)) ∨
      ((By = true) ∧ (Bz = true) ∧ ¬ (Dv = true) ∧ ¬ (Bv = true)) ∨
      ((Bu = true) ∧ (Bw = true) ∧ ¬ (Dz = true) ∧ ¬ (Bz = true)) ∨
      ((Bv = true) ∧ (Bw = true) ∧ ¬ (Dy = true) ∧ ¬ (By = true)) ∨
      ((Bv = true) ∧ (Bz = true) ∧ ¬ (Dy = true) ∧ ¬ (By = true)) ∨
      ((Bw = true) ∧ (By = true) ∧ ¬ (Dx = true) ∧ ¬ (Bx = true)) ∨
      ((Bx = true) ∧ (By = true) ∧ ¬ (Dv = true) ∧ ¬ (Bv = true)) ∨
      ((Dy = true) ∧ (Bu = true) ∧ (Bz = true)) ∨
      ((Dv = true) ∧ (Bu = true) ∧ (By = true)) ∨
      ((Dv = true) ∧ (By = true) ∧ (Bz = true)) ∨
      ((Dv = true) ∧ (Bx = true) ∧ (By = true)) ∨
      ((Dv = true) ∧ (Dy = true) ∧ (Bu = true)) ∨
      ((Dy = true) ∧ (Bu = true) ∧ (Bv = true)) ∨
      ((Dv = true) ∧ (Dy = true) ∧ (Bz = true)) ∨
      ((Dy = true) ∧ (Bv = true) ∧ (Bz = true)) ∨
      ((Dv = true) ∧ (Dy = true) ∧ (Bw = true)) ∨
      ((Dy = true) ∧ (Bv = true) ∧ (Bw = true)) ∨
      ((Dv = true) ∧ (Dy = true) ∧ (Bx = true)) ∨
      ((Dy = true) ∧ (Bv = true) ∧ (Bx = true)) ∨
      ((Du = true) ∧ (Dz = true) ∧ (By = true)) ∨
      ((Du = true) ∧ (Dz = true) ∧ (Bx = true)) ∨
      ((Bw = true) ∧ (By = true) ∧ ¬ (Dv = true) ∧ ¬ (Bv = true)) ∨
      ((Du = true) ∧ (Dz = true) ∧ (Bw = true)) ∨
      ((Dw = true) ∧ (Dx = true) ∧ (Bz = true)) ∨
      ((Dw = true) ∧ (Dx = true) ∧ (Bv = true)) ∨
      ((Dx = true) ∧ (Bw = true) ∧ (Bz = true)) ∨
      ((Du = true) ∧ (Dz = true) ∧ (Bv = true)) ∨
      ((Bu = true) ∧ (Bw = true) ∧ ¬ (Dx = true) ∧ ¬ (Bx = true)) ∨
      ((Dw = true) ∧ (Bx = true) ∧ (Bz = true)) ∨
      ((Dw = true) ∧ (Dx = true) ∧ (By = true)) ∨
      ((Dw = true) ∧ (Dx = true) ∧ (Bu = true)) ∨
      ((Dz = true) ∧ (Bu = true) ∧ (Bx = true)) := by
    intro u v w x y z pu pv pw px py pz huv huw hux huy hvw hvx hvz hwy hwz hxy hxz hyz
    -- The twelve conflicts leave only subsets of {u,z}, {v,y} or {w,x}.
    have matching :
        (v = false ∧ w = false ∧ x = false ∧ y = false) ∨
        (u = false ∧ w = false ∧ x = false ∧ z = false) ∨
        (u = false ∧ v = false ∧ y = false ∧ z = false) := by
      revert u v w x y z
      decide
    revert pu pv pw px py pz
    rcases matching with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · cases u <;> cases z <;> decide
    · cases v <;> cases y <;> decide
    · cases w <;> cases x <;> decide
  have h := check (decide Du) (decide Dv) (decide Dw) (decide Dx) (decide Dy) (decide Dz)
    (decide Bu) (decide Bv) (decide Bw) (decide Bx) (decide By) (decide Bz)
  simp only [decide_eq_true_eq] at h
  exact h muv muw mux muy mvw mvx mvz mwy mwz mxy mxz myz eu ev ew ex ey ez limit

set_option maxHeartbeats 5000000 in
theorem strategy (Du Dv Dw Dx Dy Dz Bu Bv Bw Bx By Bz : Prop)
    (muv : ¬ (Du ∧ Dv))
    (muw : ¬ (Du ∧ Dw))
    (mux : ¬ (Du ∧ Dx))
    (muy : ¬ (Du ∧ Dy))
    (mvw : ¬ (Dv ∧ Dw))
    (mvx : ¬ (Dv ∧ Dx))
    (mvz : ¬ (Dv ∧ Dz))
    (mwy : ¬ (Dw ∧ Dy))
    (mwz : ¬ (Dw ∧ Dz))
    (mxy : ¬ (Dx ∧ Dy))
    (mxz : ¬ (Dx ∧ Dz))
    (myz : ¬ (Dy ∧ Dz))
    (eu : ¬ (Du ∧ Bu))
    (ev : ¬ (Dv ∧ Bv))
    (ew : ¬ (Dw ∧ Bw))
    (ex : ¬ (Dx ∧ Bx))
    (ey : ¬ (Dy ∧ By))
    (ez : ¬ (Dz ∧ Bz))
    (limit : ((if Du ∨ Bu then 0 else 1) + (if Dv ∨ Bv then 0 else 1) + (if Dw ∨ Bw then 0 else 1) + (if Dx ∨ Bx then 0 else 1) + (if Dy ∨ By then 0 else 1) + (if Dz ∨ Bz then 0 else 1) : ℕ) ≤
      if Du ∨ Dv ∨ Dw ∨ Dx ∨ Dy ∨ Dz then 3 else 4) :
    Success Du Dv Dw Dx Dy Dz Bu Bv Bw Bx By Bz ata ∨
    Success Du Dv Dw Dx Dy Dz Bu Bv Bw Bx By Bz atb ∨
    Success Du Dv Dw Dx Dy Dz Bu Bv Bw Bx By Bz atc ∨
    Success Du Dv Dw Dx Dy Dz Bu Bv Bw Bx By Bz atd ∨
    (¬ Du ∧ ¬ Bu ∧ Success Du Dv Dw Dx Dy Dz Bu Bv Bw Bx By Bz atu) ∨
    (¬ Dv ∧ ¬ Bv ∧ Success Du Dv Dw Dx Dy Dz Bu Bv Bw Bx By Bz atv) ∨
    (¬ Dw ∧ ¬ Bw ∧ Success Du Dv Dw Dx Dy Dz Bu Bv Bw Bx By Bz atw) ∨
    (¬ Dx ∧ ¬ Bx ∧ Success Du Dv Dw Dx Dy Dz Bu Bv Bw Bx By Bz atx) ∨
    (¬ Dy ∧ ¬ By ∧ Success Du Dv Dw Dx Dy Dz Bu Bv Bw Bx By Bz aty) ∨
    (¬ Dz ∧ ¬ Bz ∧ Success Du Dv Dw Dx Dy Dz Bu Bv Bw Bx By Bz atz) := by
  have plans := patterns Du Dv Dw Dx Dy Dz Bu Bv Bw Bx By Bz
    muv muw mux muy mvw mvx mvz mwy mwz mxy mxz myz eu ev ew ex ey ez limit
  rcases plans with
    ⟨_h, _h, _h, _h⟩ |
    ⟨_h, _h, _h, _h⟩ |
    ⟨_h, _h, _h, _h⟩ |
    ⟨_h, _h, _h, _h⟩ |
    ⟨_h, _h, _h, _h⟩ |
    ⟨_h, _h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h, _h⟩ |
    ⟨_h, _h, _h, _h⟩ |
    ⟨_h, _h, _h, _h⟩ |
    ⟨_h, _h, _h, _h⟩ |
    ⟨_h, _h, _h, _h⟩ |
    ⟨_h, _h, _h, _h⟩ |
    ⟨_h, _h, _h, _h⟩ |
    ⟨_h, _h, _h, _h⟩ |
    ⟨_h, _h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h⟩ |
    ⟨_h, _h, _h⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by assumption, by assumption, by intro a b c d u v w x y z; grind only [Status, Star, aty]⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by assumption, by assumption, by intro a b c d u v w x y z; grind only [Status, Star, atu]⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by assumption, by assumption, by intro a b c d u v w x y z; grind only [Status, Star, atv]⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by assumption, by assumption, by intro a b c d u v w x y z; grind only [Status, Star, atw]⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by assumption, by assumption, by intro a b c d u v w x y z; grind only [Status, Star, atx]⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by assumption, by assumption, by intro a b c d u v w x y z; grind only [Status, Star, atw]⟩)))))))
  · exact Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, ata])
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((⟨by assumption, by assumption, by intro a b c d u v w x y z; grind only [Status, Star, atz]⟩))))))))))
  · exact Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, ata])
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by assumption, by assumption, by intro a b c d u v w x y z; grind only [Status, Star, atv]⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by assumption, by assumption, by intro a b c d u v w x y z; grind only [Status, Star, aty]⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by assumption, by assumption, by intro a b c d u v w x y z; grind only [Status, Star, aty]⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by assumption, by assumption, by intro a b c d u v w x y z; grind only [Status, Star, atv]⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((⟨by assumption, by assumption, by intro a b c d u v w x y z; grind only [Status, Star, atz]⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by assumption, by assumption, by intro a b c d u v w x y z; grind only [Status, Star, aty]⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by assumption, by assumption, by intro a b c d u v w x y z; grind only [Status, Star, aty]⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by assumption, by assumption, by intro a b c d u v w x y z; grind only [Status, Star, atx]⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by assumption, by assumption, by intro a b c d u v w x y z; grind only [Status, Star, atv]⟩))))))
  · exact Or.inr (Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, atb]))
  · exact Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, ata])
  · exact Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, ata])
  · exact Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, ata])
  · exact Or.inr (Or.inr (Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, atc])))
  · exact Or.inr (Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, atb]))
  · exact Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, ata])
  · exact Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, ata])
  · exact Or.inr (Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, atb]))
  · exact Or.inr (Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, atb]))
  · exact Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, ata])
  · exact Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, ata])
  · exact Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, ata])
  · exact Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, ata])
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by assumption, by assumption, by intro a b c d u v w x y z; grind only [Status, Star, atv]⟩))))))
  · exact Or.inr (Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, atb]))
  · exact Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, ata])
  · exact Or.inr (Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, atb]))
  · exact Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, ata])
  · exact Or.inr (Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, atb]))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by assumption, by assumption, by intro a b c d u v w x y z; grind only [Status, Star, atx]⟩))))))))
  · exact Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, ata])
  · exact Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, ata])
  · exact Or.inr (Or.inr (Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, atc])))
  · exact Or.inl (by intro a b c d u v w x y z; grind only [Status, Star, ata])

end PD
