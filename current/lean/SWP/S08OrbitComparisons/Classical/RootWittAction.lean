import SWP.S06FactorActions.Models.RootDualForm

/-! # Full actions in the coordinates used for reading and sampling -/
namespace SWP.ClassicalGeometry

open SWP.PositiveWalk
open SWP.Pairing (Mat)
variable {R : Type} [Field R] {a b h n t r : Nat}
open SWP.BlockReader (Rep)
variable {G : FinGroup n}
variable {P : Polar R r}
variable {Z : Fin n → Mat R (128+(h+h+b))}

/-- In a linear space the unused tail has dimension zero or one.
For the form groups we take Witt coordinates and the two instances
of A.14 on the ambient and coefficient spaces. -/
inductive Standard (G : FinGroup n) (Z : Fin n → Mat R (128+(h+h+b))) : Prop where
  | linear (full : BlockReader.Full G Z) (small : b ≤ 1) : Standard G Z
  | form {P : Polar R (128+(h+h+b))} (full : P.Full Z) (D : WittBasis P)
      (normal : P.Normalized) (planes : P.PlaneExtension) (columns : P.ColumnExtension) :
      Standard G Z

theorem Standard.action (hZ : Standard G Z) : Action G Z := by
  cases hZ with
  | linear full _ => exact .linear full
  | form full D _ planes _ => exact .form D.first full planes

theorem Standard.residual (hZ : Standard G Z) : Paired Z h b ∧ b ≤ 2 := by
  cases hZ with
  | linear full _ => exact ⟨linear_paired full,by omega⟩
  | form full D _ _ _ => exact ⟨D.rest.paired full,D.tail⟩

theorem Standard.basis (hZ : Standard G Z) (rep : Rep G Z) :
    ∃ (t : Nat) (B : Fin t → BlockReader.Block R (128+(h+h+b))),
      BlockReader.Basis G Z B (List.finRange t) := by
  cases hZ with
  | linear full _ => exact ⟨_,_,(linear_decomposition full).basis rep⟩
  | form full D normal _ columns =>
    obtain ⟨t,B,a⟩ := D.blocks rep full normal columns
    exact ⟨t,B,a.basis rep⟩

end SWP.ClassicalGeometry
