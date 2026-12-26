import SWP.Foundations.Mathlib.Groups
import SWP.S07OrbitRouting.Presentations.AdjacentDegrees

/-! # Standard free-presentation interface for Lemma 7.12

The source is Mathlib's actual presented group.  An explicit finite-table
conversion lets the completed coset/alternating comparison apply to it.
-/

noncomputable section

namespace SWP.AdjacentMathlib

open SWP.PositiveWalk SWP.AdjacentPairRules SWP.AdjacentOpposite
open SWP.AdjacentDegrees

variable {A : Type} [Group A] [Fintype A]

/-- A standard finite group as the project's finite group table. -/
def asTable (A : Type) [Group A] [Fintype A] : FinGroup (Fintype.card A) :=
  let e := Fintype.equivFin A
  { mul := fun x y => e (e.symm x * e.symm y)
    one := e 1
    inv := fun x => e (e.symm x)⁻¹
    mul_assoc := by intros; simp [mul_assoc]
    mul_one := by intros; simp
    one_mul := by intros; simp
    mul_inv := by intros; simp
    inv_mul := by intros; simp }

theorem mulPow_asTable (x : Fin (Fintype.card A)) :
    ∀ m : Nat, mulPow (asTable A) x m =
      (Fintype.equivFin A) ((Fintype.equivFin A).symm x ^ m) := by
  intro m
  induction m with
  | zero => simp [mulPow, asTable]
  | succ m ih => rw [mulPow, ih]; simp [asTable, pow_succ']

/-- The original pair relations, with an identity relation for `a₀`. -/
def adjacentRelators (k : Nat) : Set (FreeGroup (Fin k)) := {w |
  (∃ i : Fin k, i.val = 0 ∧ w = FreeGroup.of i) ∨
  (∃ i j : Fin k, i ≠ j ∧
    w = (FreeGroup.of i * (FreeGroup.of j)⁻¹) ^ exponent i.val j.val)}

/-- Kernel premises of the free-group universal property are exactly the
relators supplied by the already defined table relation package. -/
theorem kernel_of_relators {k : Nat} {T : Type} [Group T] [Fintype T]
    (s : Nat → T)
    (H : Relators (asTable T) (fun i => if _hi : i < k then
      (Fintype.equivFin T) (s i) else (asTable T).one) k) :
    ∀ w ∈ adjacentRelators k, FreeGroup.lift
      (fun i : Fin k => s i.val) w = 1 := by
  intro w hw
  rcases hw with ⟨i,hi,rfl⟩ | ⟨i,j,hij,rfl⟩
  · have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
    rw [FreeGroup.lift_apply_of, hi]
    have e := H.first
    rw [dite_eq_left hk] at e
    exact (Fintype.equivFin T).injective e
  · have hp := H.products i.val j.val i.isLt j.isLt (fun h => hij (Fin.ext h))
    rw [dite_eq_left i.isLt, dite_eq_left j.isLt, mulPow_asTable] at hp
    simpa [asTable] using (Fintype.equivFin T).injective hp

end SWP.AdjacentMathlib
