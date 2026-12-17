import DFA.HyperbolicForm

/-!
# Opposite subgroups of an orthogonal group in odd characteristic

For the eight-dimensional plus group we need more than the linear
block alone. A sign change on the hyperbolic pairs inverts two
families of unipotent elements. Their squares therefore lie in the
derived group, in which the projection to the simple group is defined.
-/

namespace DFA.Verification.Models
noncomputable section
open Matrix Function Classical

variable {K I J : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def orthForm (I : Type) [DecidableEq I] (D : Matrix J J K) : Matrix (Space I J) (Space I J) K :=
  blocks 0 1 0 0 0 0 0 0 D

omit [DecidableEq I] in
lemma polar_value (B : Matrix I I K) (x : Matrix I Unit K) :
    quad (B+Bᵀ) x = (2:K) • quad B x := by
  have e : (quad B x)ᵀ = quad B x := by
    ext i j
    cases i
    cases j
    rfl
  unfold quad at *
  rw [transpose_mul, transpose_mul,transpose_transpose, ← Matrix.mul_assoc] at e
  rw [Matrix.mul_add,Matrix.add_mul,e,two_smul]

lemma orthogonal_of_polar {B : Matrix I I K} {A : SL I K} (odd : (2:K)≠0)
    (h : pull (RingHom.id K) (B+Bᵀ) A = B+Bᵀ) : A ∈ orthogonal B := by
  intro x
  have same := orthogonal_of_pull (B:=B+Bᵀ) (A:=A) h x
  rw [polar_value,polar_value] at same
  simpa only [inv_smul_smul₀ odd] using congrArg (fun y => (2:K)⁻¹ • y) same

omit [Fintype I] [Fintype J] [DecidableEq J] in
lemma polar_gram (D : Matrix J J K) :
    orthForm I D + (orthForm I D)ᵀ = gram I (RingHom.id K) 1 (D+Dᵀ) := by
  simp only [orthForm,gram,blocks_transpose,transpose_one,transpose_zero,blocks_add,
    zero_add,add_zero,RingHom.id_apply,one_smul]

def signFlip (I J K : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field K] :
    SL (Space I J) K :=
  ⟨blocks (-1) 0 0 0 (-1) 0 0 0 1,by
    rw [blocks_diag,det_fromBlocks_zero₂₁,det_fromBlocks_zero₂₁,det_neg,det_one,det_one,
      mul_one,mul_one,← mul_pow,neg_mul_neg,one_mul,one_pow]⟩

lemma signFlip_mem (D : Matrix J J K) : signFlip I J K ∈ orthogonal (orthForm I D) := by
  apply orthogonal_of_pull
  simp only [orthForm,signFlip,blocks_transpose,transpose_one,transpose_zero,
    transpose_neg,blocks_mul,Matrix.neg_mul,Matrix.mul_neg,Matrix.one_mul,Matrix.mul_one,
    Matrix.zero_mul,Matrix.mul_zero,neg_zero,zero_add,add_zero,neg_neg]

lemma square_commutator {G : Type} [Group G] (u s : G) (inv : u*s*u=s) :
    u*u ∈ commutator G := by
  have flip : s*u⁻¹=u*s := (eq_mul_inv_of_mul_eq inv).symm
  have e : ⁅u,s⁆ = u*u := by
    rw [commutatorElement_def,mul_assoc u s,flip,← mul_assoc,mul_inv_cancel_right]
  rw [← e]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

variable {M : Matrix I I K} {R : Matrix I J K} {X : Matrix J I K} {D : Matrix J J K}

lemma above_square (h : above M R X ∈ orthogonal (orthForm I D)) (eq : M+M=R*X) :
    (⟨above M R X,h⟩ : orthogonal (orthForm I D)) * ⟨above M R X,h⟩ ∈
      commutator (orthogonal (orthForm I D)) := by
  apply square_commutator _ ⟨signFlip I J K, signFlip_mem D⟩
  apply Subtype.ext
  apply Subtype.ext
  change ((above M R X).val * (signFlip I J K).val) * (above M R X).val = _
  simp only [signFlip,above,blocks_mul,Matrix.zero_mul,Matrix.mul_zero,Matrix.neg_mul,
    Matrix.mul_neg,Matrix.one_mul,Matrix.mul_one,zero_add,add_zero,neg_zero,neg_neg,
    neg_add_cancel,add_neg_cancel,← neg_add,eq]

lemma below_square (h : below M R X ∈ orthogonal (orthForm I D)) (eq : M+M=R*X) :
    (⟨below M R X,h⟩ : orthogonal (orthForm I D)) * ⟨below M R X,h⟩ ∈
      commutator (orthogonal (orthForm I D)) := by
  apply square_commutator _ ⟨signFlip I J K, signFlip_mem D⟩
  apply Subtype.ext
  apply Subtype.ext
  change ((below M R X).val * (signFlip I J K).val) * (below M R X).val = _
  simp only [signFlip,below,blocks_mul,Matrix.zero_mul,Matrix.mul_zero,Matrix.neg_mul,
    Matrix.mul_neg,Matrix.one_mul,Matrix.mul_one,zero_add,add_zero,neg_zero,neg_neg,
    neg_add_cancel,add_neg_cancel,← neg_add,eq]

end
end DFA.Verification.Models
