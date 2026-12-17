import DFA.Elementary

/-!
# Isometries from a pair of dual representations

The same block homomorphism works for alternating, Hermitian and
quadratic forms. In even characteristic the quadratic form is kept
as a quadratic form throughout, without replacing it by its polar form.
-/

namespace DFA.Verification.Models
noncomputable section
open Matrix Function

variable {I J K L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field K] [Field L]

def pad (J : Type) [Fintype J] [DecidableEq J] : SL I K →* SL (I ⊕ J) K where
  toFun A := ⟨fromBlocks (A : Matrix I I K) 0 0 1, by
    rw [det_fromBlocks_zero₂₁,A.prop,det_one,mul_one]⟩
  map_one' := Subtype.ext fromBlocks_one
  map_mul' A B := by
    apply Subtype.ext
    change fromBlocks ((A : Matrix I I K) * (B : Matrix I I K)) 0 0 1 =
      fromBlocks (A : Matrix I I K) 0 0 1 * fromBlocks (B : Matrix I I K) 0 0 1
    simp only [fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,Matrix.one_mul]

lemma pad_injective : Injective (pad (I:=I) (K:=K) J) := by
  intro A B e
  exact SpecialLinearGroup.ext A B (fun i j =>
    congrArg (fun X : SL (I ⊕ J) K => X.val (Sum.inl i) (Sum.inl j)) e)

def dualPair : SL I K →* SL (I ⊕ I) K where
  toFun A := ⟨fromBlocks (A : Matrix I I K) 0 0 ((A⁻¹ : SL I K) : Matrix I I K)ᵀ, by
    rw [det_fromBlocks_zero₂₁,det_transpose,A.prop,(A⁻¹).prop,mul_one]⟩
  map_one' := by
    apply Subtype.ext
    change fromBlocks (1 : Matrix I I K) 0 0 (↑((1 : SL I K)⁻¹) : Matrix I I K)ᵀ = 1
    rw [inv_one,SpecialLinearGroup.coe_one,transpose_one,fromBlocks_one]
  map_mul' A B := by
    apply Subtype.ext
    change fromBlocks (↑(A*B) : Matrix I I K) 0 0 (↑((A*B)⁻¹) : Matrix I I K)ᵀ =
      fromBlocks A.val 0 0 (A⁻¹).valᵀ * fromBlocks B.val 0 0 (B⁻¹).valᵀ
    simp only [mul_inv_rev,SpecialLinearGroup.coe_mul,transpose_mul,fromBlocks_multiply,
      Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]

lemma dualPair_injective : Injective (dualPair (I:=I) (K:=K)) := by
  intro A B e
  exact SpecialLinearGroup.ext A B (fun i j =>
    congrArg (fun X : SL (I ⊕ I) K => X.val (Sum.inl i) (Sum.inl j)) e)

lemma extension_injective (e : K →+* L) : Injective (SpecialLinearGroup.map (n:=I) e) := by
  intro A B eq
  apply SpecialLinearGroup.ext
  intro i j
  exact e.injective (congrArg (fun X : SL I L => X.val i j) eq)

/-- The matrix of a sesquilinear form after applying A to both arguments. -/
def pull (σ : K →+* K) (B : Matrix I I K) (A : SL I K) :=
  ((SpecialLinearGroup.map σ A).val)ᵀ * B * A.val

lemma pull_one (σ : K →+* K) (B : Matrix I I K) : pull σ B 1 = B := by
  simp [pull]

lemma pull_mul (σ : K →+* K) (B : Matrix I I K) (A C : SL I K) :
    pull σ B (A*C) = pull σ (pull σ B A) C := by
  simp only [pull, map_mul, SpecialLinearGroup.coe_mul, transpose_mul, Matrix.mul_assoc]

/-- The special isometry group of B with respect to the automorphism σ. -/
def isometries (σ : K →+* K) (B : Matrix I I K) : Subgroup (SL I K) where
  carrier := {A | pull σ B A = B}
  one_mem' := pull_one σ B
  mul_mem' := by
    intro A C a c
    change pull σ B A = B at a
    change pull σ B (A*C) = B
    rw [pull_mul,a]
    exact c
  inv_mem' := by
    intro A a
    change pull σ B A = B at a
    change pull σ B A⁻¹ = B
    calc
      _ = pull σ (pull σ B A) A⁻¹ := by rw [a]
      _ = B := by rw [← pull_mul,mul_inv_cancel,pull_one]

def quad (B : Matrix I I K) (x : Matrix I Unit K) := xᵀ * B * x

/-- The determinant-one isometries of x ↦ xᵀ B x. -/
def orthogonal (B : Matrix I I K) : Subgroup (SL I K) where
  carrier := {A | ∀ x, quad B (A.val * x) = quad B x}
  one_mem' := by
    intro x
    rw [SpecialLinearGroup.coe_one,Matrix.one_mul]
  mul_mem' := by
    intro A C a c x
    rw [SpecialLinearGroup.coe_mul,Matrix.mul_assoc,a]
    exact c x
  inv_mem' := by
    intro A a x
    have e := a ((A⁻¹).val*x)
    rw [← Matrix.mul_assoc,← SpecialLinearGroup.coe_mul,mul_inv_cancel,
      SpecialLinearGroup.coe_one,Matrix.one_mul] at e
    exact e.symm

lemma orthogonal_of_pull {B : Matrix I I K} {A : SL I K}
    (h : A.valᵀ * B * A.val = B) : A ∈ orthogonal B := by
  intro x
  unfold quad
  rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ B,Matrix.mul_assoc xᵀ,
    ← Matrix.mul_assoc A.valᵀ,h]

lemma id_pull (B : Matrix I I K) (A : SL I K) :
    pull (RingHom.id K) B A = A.valᵀ * B * A.val := rfl

lemma pad_preserves (A : SL I K) {B : Matrix I I K} (D : Matrix J J K)
    (h : A.valᵀ * B * A.val = B) :
    (pad J A).valᵀ * fromBlocks B 0 0 D * (pad J A).val = fromBlocks B 0 0 D := by
  change (fromBlocks A.val 0 0 (1 : Matrix J J K))ᵀ * _ *
    fromBlocks A.val 0 0 (1 : Matrix J J K) = _
  simp only [fromBlocks_transpose,transpose_zero,transpose_one,fromBlocks_multiply,
    Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,Matrix.one_mul,Matrix.mul_one,h]

/-- The two isotropic summands are mutually dual. The lower-left
block is I for a symmetric form, −I for an alternating form and 0
when we want the quadratic polynomial xᵀy. -/
lemma dual_preserves (A : SL I K) {D : Matrix I I K}
    (low : D=1 ∨ D= -1 ∨ D=0) :
    (dualPair A).valᵀ * fromBlocks 0 1 D 0 * (dualPair A).val = fromBlocks 0 1 D 0 := by
  have inv : (A⁻¹).val * A.val = 1 := by
    rw [← SpecialLinearGroup.coe_mul,inv_mul_cancel,SpecialLinearGroup.coe_one]
  have tr : A.valᵀ * (A⁻¹).valᵀ = 1 := by rw [← transpose_mul,inv,transpose_one]
  change (fromBlocks A.val 0 0 (A⁻¹).valᵀ)ᵀ * _ * fromBlocks A.val 0 0 (A⁻¹).valᵀ = _
  rcases low with rfl|rfl|rfl <;>
    simp only [fromBlocks_transpose,transpose_zero,transpose_transpose,fromBlocks_multiply,
      Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,Matrix.one_mul,Matrix.mul_one,
      Matrix.mul_neg,Matrix.neg_mul,neg_zero,inv,tr]

end
end DFA.Verification.Models
