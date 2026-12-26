import SWP.Foundations.SubgroupNumbering

/-! # Finding a repeated value in a finite list -/

namespace SWP.Parameters

open SWP.PositiveWalk SWP.Counting SWP.Section
variable {W : Type} [Zero W] [One W] [Add W] [Mul W] [LE W] {B : Nat → W} {H i j k m : Nat}

variable {P : Nat} {h : W}

section

open SWP.CosetWords (Whole)

theorem duplicate (f : Fin m → Fin k) : m ≤ k ∨ ∃ i j, i ≠ j ∧ f i = f j := by
  let _ : DecidablePred (fun i => ∃ j, i ≠ j ∧ f i = f j) :=
    fun i => existsDec (fun j => i ≠ j ∧ f i = f j)
  rcases casesOf (fun i => ∃ j, i ≠ j ∧ f i = f j) with hit|no
  · exact .inr hit
  have inj (i j) (_ : Whole i) (_ : Whole j) (eq : f i = f j) : i = j := by
    by_cases e : i = j
    · exact e
    exact (no i ⟨j,e,eq⟩).elim
  have h := card_inj (H:=Whole) (B:=Whole) f (fun _ _ => trivial) inj
  rw [card_full (P:=Whole) (fun _ => trivial),card_full (P:=Whole) (fun _ => trivial)] at h
  exact .inl h

end

end SWP.Parameters
