import DFA.OrthogonalRadical
import DFA.OppositeBlocks
import DFA.LinearSize

/-!
# Explicit elements in the derived orthogonal group
-/

namespace DFA.Verification.Models
noncomputable section
open Matrix Function Classical

variable {K I J : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev omegaGroup (I : Type) [Fintype I] [DecidableEq I] (D : Matrix J J K) :=
  commutator (orthogonal (orthForm I D))

def omegaInclusion (I : Type) [Fintype I] [DecidableEq I] (D : Matrix J J K) :
    omegaGroup I D →* SL (Space I J) K :=
  (orthogonal (orthForm I D)).subtype.comp (omegaGroup I D).subtype

lemma omega_injective (D : Matrix J J K) : Injective (omegaInclusion I D) :=
  (orthogonal (orthForm I D)).subtype_injective.comp (omegaGroup I D).subtype_injective

lemma opposite_elements (odd : (2:K)≠0) (D : Matrix J J K) :
    ∃ (M : Matrix J I K → Matrix I I K) (R : Matrix J I K → Matrix I J K),
    ∀ X : Matrix J I K,
      (∃ u, omegaInclusion I D u = above (M X) (R X) (X+X)) ∧
      (∃ v, omegaInclusion I D v = below (M X) (R X) (X+X)) := by
  let σ := RingHom.id K
  let E := D+Dᵀ
  let b := (2:K)⁻¹
  have inv : Involutive σ := fun _ => rfl
  have tr : b+σ b=1 := by
    change b+b=1
    rw [← two_mul,mul_inv_cancel₀ odd]
  have herm : transposeMap σ E=E := by
    change (D+Dᵀ)ᵀ = D+Dᵀ
    rw [transpose_add,transpose_transpose,add_comm]
  have skew : transposeMap σ (0 : Matrix I I K)= -0 := (neg_zero : -(0:Matrix I I K) = 0).symm
  let m (X : Matrix J I K) := cross σ 1 b E X 0
  let r (X : Matrix J I K) := side σ 1 E X
  refine ⟨fun X => m X+m X+r X*X,fun X => r X+r X,?_⟩
  intro X
  have pair : m X+m X=r X*X := by
    have sum : b+b=1 := tr
    simp only [m,r,cross,side,map_one,inv_one,one_smul,zero_sub,← neg_add,
      ← add_smul,sum,Matrix.neg_mul]
  have up : above (m X) (r X) X ∈ orthogonal (orthForm I D) := by
    apply orthogonal_of_polar odd
    rw [polar_gram]
    exact above_pull inv one_ne_zero tr herm skew X
  have down : below (m X) (r X) X ∈ orthogonal (orthForm I D) := by
    apply orthogonal_of_polar odd
    rw [polar_gram]
    exact below_pull inv one_ne_zero tr herm skew X
  constructor
  · refine ⟨⟨_,above_square up pair⟩,?_⟩
    apply Subtype.ext
    change (above (m X) (r X) X).val * (above (m X) (r X) X).val = _
    simp only [above,blocks_mul,Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,
      zero_add,add_zero]
  · refine ⟨⟨_,below_square down pair⟩,?_⟩
    apply Subtype.ext
    change (below (m X) (r X) X).val * (below (m X) (r X) X).val = _
    simp only [below,blocks_mul,Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,
      zero_add,add_zero]

lemma omega_middle (D : Matrix J J K) (rank : 3≤Fintype.card I) (A : SL I K) :
    ∃ g, (omegaInclusion I D g).val = blocks A.val 0 0 0 (A⁻¹).valᵀ 0 0 0 1 := by
  let f := (pad J).comp (dualPair (I:=I) (K:=K))
  have mem (C : SL I K) : f C ∈ orthogonal (orthForm I D) := by
    apply orthogonal_of_pull
    rw [orthForm,blocks_diag]
    exact pad_preserves (dualPair C) D (dual_preserves C (.inr (.inr rfl)))
  let j := f.codRestrict (orthogonal (orthForm I D)) mem
  have e : j A ∈ (commutator (SL I K)).map j := ⟨A,perfect rank A,rfl⟩
  rw [map_commutator_eq] at e
  refine ⟨⟨j A,Subgroup.commutator_mono le_top le_top e⟩,?_⟩
  rw [blocks_diag]
  rfl

end
end DFA.Verification.Models
