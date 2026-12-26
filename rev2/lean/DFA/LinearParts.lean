import DFA.SimpleSections
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Solvable subgroups of a matrix group

Extend the scalars of the faithful representation to an
algebraic closure. This does not change its dimension, and
entrywise injectivity preserves faithfulness.
-/
namespace DFA.Revision.Solvable
noncomputable section
open Classical Function Module Matrix

variable {F G I : Type} [Field F] [Group G] [Fintype I] [DecidableEq I]
    {ρ : G →* Matrix I I F} {L : ℕ}

def extend (F I : Type) [Field F] [Fintype I] [DecidableEq I] :
    Matrix I I F →* End (AlgebraicClosure F) (I → AlgebraicClosure F) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp
    (algebraMap F (AlgebraicClosure F)).mapMatrix.toMonoidHom

lemma extend_injective : Injective (extend F I) := by
  intro A B e
  have a : (algebraMap F (AlgebraicClosure F)).mapMatrix A=
      (algebraMap F (AlgebraicClosure F)).mapMatrix B := Matrix.toLinAlgEquiv'.injective e
  ext i j
  exact (algebraMap F (AlgebraicClosure F)).injective
    (congrArg (fun M : Matrix I I (AlgebraicClosure F) => M i j) a)

theorem parts (len : Descent.CoarseLength) (faith : Injective ρ) (dim : Fintype.card I≤L) :
    Series.SolubleParts G L := by
  intro T _ _ p inj
  let f := (extend F I).comp (ρ.comp p)
  have full : Injective f := extend_injective.comp (faith.comp inj)
  have size : finrank (AlgebraicClosure F) (I → AlgebraicClosure F)<2^gain L := by
    rw [finrank_pi]
    exact (dim.trans (Nat.le_succ _)).trans_lt (Nat.lt_pow_succ_log_self (by decide) _)
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  exact full ((length _ len _ T _ size f x hx).trans (map_one f).symm)

end
end DFA.Revision.Solvable
