import SWP.S07OrbitRouting.Presentations.AdjacentPresentation

/-! # All degrees for the alternating presentation

The substantive coset and sorting proof supplies `d = k+2`.  Degrees zero and
one are not counterexamples: their empty alphabet has only the empty word,
so the original presentation is already trivial.  This file constructs the
matching trivial alternating model and finishes the degree-uniform statement.
-/

namespace SWP.AdjacentDegrees

open SWP.PositiveWalk SWP.Support
open SWP.Pure
open SWP.AdjacentOpposite SWP.AdjacentAlternating
open SWP.AdjacentPresentation

set_option genInjectivity false in
/-- A faithful full alternating model at the natural degree, not merely at
`d+2`.  The record is used uniformly for all finite degrees. -/
structure DegreeModel (d : Nat) where
  size : Nat
  size_order : size = SWP.Label.order d
  group : FinGroup size
  action : Action group d
  alternating : Alternating action

/-- The point in a one-element group. -/
def unitPoint : Fin 1 := ⟨0,Nat.zero_lt_one⟩

theorem unit_unique (x : Fin 1) : x = unitPoint := by
  apply Fin.ext
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x.isLt)

/-- The one-element group, explicitly rather than a guessed group table. -/
def unitGroup : FinGroup 1 where
  mul _ _ := unitPoint
  one := unitPoint
  inv _ := unitPoint
  mul_assoc _ _ _ := rfl
  mul_one := fun a => (unit_unique a).symm
  one_mul := fun a => (unit_unique a).symm
  mul_inv _ := rfl
  inv_mul _ := rfl

/-- The unique action of the trivial group on the empty or singleton domain. -/
def unitAction (d : Nat) : Action unitGroup d where
  act _ x := x
  one _ := rfl
  mul _ _ _ := rfl

/-- The trivial group is alternating whenever the degree is at most one. -/
def trivial_canonical {d : Nat} (low : d ≤ 1) : DegreeModel d where
  size := 1
  size_order := by
    cases d with
    | zero => rfl
    | succ d =>
        have hd : d = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ low)
        subst d
        rfl
  group := unitGroup
  action := unitAction d
  alternating := {
    faithful := by
      intro x y _
      exact (unit_unique x).trans (unit_unique y).symm
    even := by
      intro x
      rw [unit_unique x]
      exact SWP.Support.even_id
    full := by
      intro f _
      refine ⟨unitPoint,?_⟩
      intro i
      cases d with
      | zero => exact Fin.elim0 i
      | succ d =>
          have hd : d = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ low)
          subst d
          dsimp only [unitAction]
          exact (unit_unique i).trans (unit_unique (f i)).symm }

/-- Every element represented by an empty alphabet is the identity. -/
theorem unit_of_empty_alphabet {n : Nat} {G : FinGroup n} {a : Nat → Fin n}
    (U : Universal G a 0) (g : Fin n) : g = G.one := by
  obtain ⟨w,hw⟩ := U.generate g
  rw [← hw]
  induction w with
  | nil => rfl
  | cons l w ih => exact Fin.elim0 l.1

/-- The universal original presentation is therefore already isomorphic to
its constructed trivial alternating target at a low degree. -/
theorem small_presentation {n : Nat} {G : FinGroup n} {a : Nat → Fin n}
    (d : Nat) (low : d ≤ 1) (U : Universal G a 0) :
    ∃ pi : Fin n → Fin (trivial_canonical low).size,
      Iso G (trivial_canonical low).group pi := by
  let M := trivial_canonical low
  let pi : Fin n → Fin M.size := fun _ => M.group.one
  have all_one (x : Fin n) : x = G.one := unit_of_empty_alphabet U x
  have target_one (y : Fin M.size) : y = M.group.one := by
    exact unit_unique y
  refine ⟨pi,?_⟩
  refine ⟨?_,?_,?_⟩
  · intro x y
    exact M.group.one_mul M.group.one
  · intro x y _
    exact all_one x |>.trans (all_one y).symm
  · intro y
    exact ⟨G.one,(target_one y).symm⟩

/-- Every constructed alternating model appears as a quotient image of the
original relations, and the presentation map is bijective.  For `d ≤ 1` the
original alphabet is empty and the small proof above applies.  For `d ≥ 2`
we instantiate the completed coset/sorting proof at `k = d-2`. -/
theorem adjacent_presentation_all (d : Nat) {n : Nat} {G : FinGroup n}
    {a : Nat → Fin n} (U : Universal G a (d-1)) :
    ∃ M : DegreeModel d, ∃ pi : Fin n → Fin M.size, Iso G M.group pi := by
  cases d with
  | zero =>
      exact ⟨trivial_canonical (Nat.zero_le 1),
        small_presentation 0 (Nat.zero_le 1) U⟩
  | succ d =>
    cases d with
    | zero =>
        exact ⟨trivial_canonical (Nat.le_refl 1),
          small_presentation 1 (Nat.le_refl 1) U⟩
    | succ k =>
      have U' : Universal G a (k+1) := U
      obtain ⟨M,pi,iso,_images⟩ := AdjacentPresentation.adjacent_presentation U'
      let N : DegreeModel (k+2) := {
        size := M.size
        size_order := M.size_order
        group := M.group
        action := M.action
        alternating := M.alternating }
      exact ⟨N,pi,iso⟩

end SWP.AdjacentDegrees
