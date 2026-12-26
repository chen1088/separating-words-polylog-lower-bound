import DFA.DualPairs

/-!
# Special unitary groups and their fixed subfield

An extension of scalars commutes with the two block constructions.
For dimension three we use an alternating plane times a scalar in
the quadratic extension. Elementary generation proves the plane
identity over every field, including characteristic two.
-/

namespace DFA.Verification.Models
noncomputable section
open Matrix Function

variable {I J K L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field K] [Field L]

lemma map_pad (e : K →+* L) (A : SL I K) :
    SpecialLinearGroup.map e (pad J A) = pad J (SpecialLinearGroup.map e A) := by
  apply SpecialLinearGroup.ext
  intro i j
  cases i <;> cases j <;>
    simp [pad,SpecialLinearGroup.map,RingHom.mapMatrix,Matrix.one_apply]

lemma map_dualPair (e : K →+* L) (A : SL I K) :
    SpecialLinearGroup.map e (dualPair A) = dualPair (SpecialLinearGroup.map e A) := by
  apply SpecialLinearGroup.ext
  intro i j
  cases i <;> cases j <;>
    simp [dualPair, ← map_inv, -SpecialLinearGroup.coe_inv,
      SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix]

abbrev Plane := Fin 1 ⊕ Unit

abbrev HyperbolicPlane := Unit ⊕ Unit

/-- A Hermitian plane when σ(c) = −c. -/
def planeForm (c : L) : Matrix HyperbolicPlane HyperbolicPlane L :=
  fromBlocks 0 (of fun _ _ => c) (of fun _ _ => -c) 0

lemma plane_shear {i j : HyperbolicPlane} (ne : i ≠ j) (a c : L) :
    (shear ne a).valᵀ * planeForm c * (shear ne a).val = planeForm c := by
  have unit (r s : Unit) : (r=s) ↔ True := iff_true_intro (Subsingleton.elim _ _)
  cases i <;> cases j
  · exact (ne (congrArg Sum.inl (Subsingleton.elim _ _))).elim
  · ext x y
    cases x <;> cases y <;>
      simp [shear,planeForm,Matrix.mul_apply,Fintype.sum_sum_type,transvection,
        stdBasisMatrix,Matrix.one_apply,unit,mul_comm]
  · ext x y
    cases x <;> cases y <;>
      simp [shear,planeForm,Matrix.mul_apply,Fintype.sum_sum_type,transvection,
        stdBasisMatrix,Matrix.one_apply,unit,mul_comm]
  · exact (ne (congrArg Sum.inr (Subsingleton.elim _ _))).elim

lemma plane_identity (c : L) (A : SL HyperbolicPlane L) :
    A.valᵀ * planeForm c * A.val = planeForm c := by
  have mem : A ∈ isometries (RingHom.id L) (planeForm c) :=
    generated _ (fun _ _ ne a => plane_shear ne a c) A
  exact mem

variable {σ : L →+* L} {e : K →+* L}

lemma scalar_fixed (fix : ∀ x : K, σ (e x)=e x) (A : SL I K) :
    SpecialLinearGroup.map σ (SpecialLinearGroup.map e A) = SpecialLinearGroup.map e A :=
  SpecialLinearGroup.ext _ _ (fun i j => fix (A.val i j))

lemma unitary_plane (fix : ∀ x : K, σ (e x)=e x) (c : L) (A : SL HyperbolicPlane K) :
    pad Unit (SpecialLinearGroup.map e A) ∈
      isometries σ (fromBlocks (planeForm c) 0 0 (1 : Matrix Unit Unit L)) := by
  change pull σ _ _ = _
  unfold pull
  rw [map_pad,scalar_fixed fix]
  exact pad_preserves _ _ (plane_identity c _)

lemma unitary_pairs (fix : ∀ x : K, σ (e x)=e x) (A : SL I K) :
    pad J (dualPair (SpecialLinearGroup.map e A)) ∈
      isometries σ (fromBlocks (fromBlocks 0 1 1 0) 0 0 (1 : Matrix J J L)) := by
  change pull σ _ _ = _
  unfold pull
  rw [map_pad,map_dualPair,scalar_fixed fix]
  exact pad_preserves _ _ (dual_preserves _ (.inl rfl))

end
end DFA.Verification.Models
